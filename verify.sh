#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
if ! command -v lake >/dev/null 2>&1; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
if rg -n '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|unsafe)[[:space:]]' --glob '*.lean' --glob '!.lake/**' .; then
  printf '%s\n' 'Verification rejected: admitted proof or unsupported trust escape.' >&2
  exit 1
fi
lake build
lake exe radix_checks
audit_output=$(mktemp)
trap 'rm -f -- "$audit_output"' EXIT
lake env lean ProofAudit.lean | tee "$audit_output"
if rg -q 'sorryAx' "$audit_output"; then
  printf '%s\n' 'Verification rejected: an audited theorem depends on sorryAx.' >&2
  exit 1
fi
printf '%s\n' 'Verification complete.'
