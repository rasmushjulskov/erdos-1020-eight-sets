# Reproducible Linux verification environment for the r = 8, k = 4 Erdős #1020 proof.
#
# Quick offline + red-team + finite recount + upstream spec check (no Lean build):
#   docker build --target quick -t erdos1020-quick .
#   docker run --rm erdos1020-quick
#
# Full Lean 4.34.1 + pinned Mathlib environment (for smoke test or full --build --fresh):
#   docker build --target lean -t erdos1020-lean .
#   docker run --rm erdos1020-lean python3 -B proof/verify.py --build --mathlib /opt/mathlib4 --target FCDefinitions --work /tmp/smoke
#   docker run --rm -v "$PWD/.verify-linux:/work" erdos1020-lean \
#       python3 -B proof/verify.py --build --mathlib /opt/mathlib4 --work /work --jobs 4 --fresh

FROM ubuntu:24.04 AS quick

ENV DEBIAN_FRONTEND=noninteractive \
    PYTHONUNBUFFERED=1 \
    TZ=UTC

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    g++ \
    git \
    python3 \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /repo
COPY . /repo

# Default command runs every fast independent audit (offline manifest/evidence check,
# verifier regression tests, deep static soundness audit + C++17 empirical falsifier +
# mutation tests, and the full 515M-input exact-rational C++/Python finite recount).
CMD ["sh", "-c", "\
    python3 -B review/check.py --offline --red-team --recount && \
    python3 -B ci/lean_ci.py plan \
"]

FROM quick AS lean

ARG LEAN_TOOLCHAIN=leanprover/lean4:v4.34.1
ARG MATHLIB_REV=d13f23b723b8a846827a245b89c10fc7d3f11612

ENV ELAN_HOME=/opt/elan \
    PATH=/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

# Install official Elan + pinned Lean 4.34.1 (commit 5045d0056413266e57c625dcd7c365b10e377c52)
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain "${LEAN_TOOLCHAIN}" && \
    lean --version && \
    leanchecker --help >/dev/null 2>&1 || true

# Fetch pinned Mathlib4 revision and download only the prebuilt .olean cache for the
# 23 directly imported Mathlib modules listed in proof/MathlibModules.txt.
RUN git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git /opt/mathlib4 && \
    git -C /opt/mathlib4 checkout --detach "${MATHLIB_REV}" && \
    cd /opt/mathlib4 && \
    xargs lake exe cache get < /repo/proof/MathlibModules.txt

CMD ["sh", "-c", "\
    python3 -B proof/verify.py --check && \
    python3 -B proof/tests/test_verifier.py && \
    python3 -B scripts/red_team.py && \
    python3 -B proof/verify.py --build --mathlib /opt/mathlib4 --target FCDefinitions --work /tmp/smoke \
"]
