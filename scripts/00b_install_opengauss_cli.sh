#!/usr/bin/env bash
# =============================================================================
# scripts/00b_install_opengauss_cli.sh
# One-time OpenGauss CLI setup for fep_formal.
#
# Fetches one pinned, checksum-verified OpenGauss source tree into
# ~/.gauss_src (override with FEP_FORMAL_GAUSS_SRC_DIR) and runs the installer
# in headless/plain mode. It never follows a branch tip or a moving tag.
# Pass --verify-only to fetch and validate the tree without installing.
# =============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

# ── Pinned source ─────────────────────────────────────────────────────────────
# Reviewed revision: f87633900ae185b8037bf451a914fe7eeae1eb08
# Upstream ref at review: refs/heads/main
# Commit date: 2026-04-05; archived by Software Heritage on 2026-05-01.
#
# The canonical repository https://github.com/math-inc/OpenGauss.git returned
# 404 when this pin was reviewed on 2026-12-23, so no live ref can be verified.
# This revision is preserved in Software Heritage as a content-addressed
# directory (SWHID below); the archive and the installer script are both
# checked against SHA-256 values recorded here, so a changed archive fails
# closed instead of installing unreviewed code.
OPENGAUSS_COMMIT="f87633900ae185b8037bf451a914fe7eeae1eb08"
OPENGAUSS_TREE="swh:1:dir:aa3768f7cf5dd06d01a972bc8ed789f7b43246fb"
OPENGAUSS_ARCHIVE="https://archive.softwareheritage.org/api/1/vault/flat/${OPENGAUSS_TREE}/raw/"
OPENGAUSS_ARCHIVE_SHA256="ab861e0b6b504f2b81f94b0ee6862fd624c1cb16ce3973cf71c08fde5c8aa24e"
OPENGAUSS_INSTALL_SH_SHA256="5d7b5bc4e312d611a148addb99fb1b530d501f57f15db10ff7315abd0b792fdf"
PIN_FILE_NAME=".fep_formal_opengauss_pin"

# ── Color output ──────────────────────────────────────────────────────────────
RED='\033[0;31m'; GREEN='\033[0;32m'; YELLOW='\033[1;33m'; NC='\033[0m'
ok()   { echo -e "${GREEN}✔${NC}  $*"; }
warn() { echo -e "${YELLOW}⚠${NC}  $*"; }
fail() { echo -e "${RED}✘${NC}  $*" >&2; exit 1; }
info() { echo -e "   $*"; }

echo ""
echo "╔══════════════════════════════════════════════════════════════════════╗"
echo "║  fep_formal — OpenGauss CLI Setup                                      ║"
echo "╚══════════════════════════════════════════════════════════════════════╝"
echo ""

VERIFY_ONLY=0
case "${1:-}" in
    "") ;;
    --verify-only) VERIFY_ONLY=1 ;;
    *) fail "unknown argument: $1 (supported: --verify-only)" ;;
esac

GAUSS_SRC_DIR="${FEP_FORMAL_GAUSS_SRC_DIR:-${HOME}/.gauss_src}"

sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1" | awk '{print $1}'
    else
        fail "need sha256sum or shasum to verify the pinned OpenGauss source"
    fi
}

write_pin_file() {
    {
        printf 'commit=%s\n' "$OPENGAUSS_COMMIT"
        printf 'tree=%s\n' "$OPENGAUSS_TREE"
        printf 'archive_sha256=%s\n' "$OPENGAUSS_ARCHIVE_SHA256"
    } > "$GAUSS_SRC_DIR/$PIN_FILE_NAME"
}

verify_pin() {
    local pin_file="$GAUSS_SRC_DIR/$PIN_FILE_NAME" actual

    if [[ -f "$pin_file" ]]; then
        grep -qx "commit=${OPENGAUSS_COMMIT}" "$pin_file" \
            || fail "$GAUSS_SRC_DIR is not the pinned OpenGauss revision. Set FEP_FORMAL_GAUSS_SRC_DIR to a new path or remove the directory yourself."
        grep -qx "tree=${OPENGAUSS_TREE}" "$pin_file" \
            || fail "$GAUSS_SRC_DIR has a different recorded tree. Set FEP_FORMAL_GAUSS_SRC_DIR to a new path or remove the directory yourself."
    elif [[ -d "$GAUSS_SRC_DIR/.git" ]]; then
        # Accept an existing Git checkout only when HEAD is already the pinned
        # commit. Never fast-forward it from a branch.
        local existing
        existing="$(git -C "$GAUSS_SRC_DIR" rev-parse HEAD 2>/dev/null || true)"
        if [[ "$existing" == "$OPENGAUSS_COMMIT" ]]; then
            write_pin_file
        else
            fail "$GAUSS_SRC_DIR is at ${existing:-an unknown revision}, not ${OPENGAUSS_COMMIT}. Set FEP_FORMAL_GAUSS_SRC_DIR to a new path or remove the directory yourself."
        fi
    else
        fail "$GAUSS_SRC_DIR exists without the pinned revision record. Set FEP_FORMAL_GAUSS_SRC_DIR to a new path or remove the directory yourself."
    fi

    [[ -f "$GAUSS_SRC_DIR/scripts/install.sh" ]] || fail "pinned OpenGauss tree has no scripts/install.sh"
    actual="$(sha256_file "$GAUSS_SRC_DIR/scripts/install.sh")"
    [[ "$actual" == "$OPENGAUSS_INSTALL_SH_SHA256" ]] \
        || fail "OpenGauss installer checksum mismatch (expected $OPENGAUSS_INSTALL_SH_SHA256, got $actual); refusing to install"
}

fetch_pinned_tree() {
    local workdir archive actual
    mkdir -p "$(dirname "$GAUSS_SRC_DIR")"
    workdir="$(mktemp -d "$(dirname "$GAUSS_SRC_DIR")/.fep-formal-opengauss.XXXXXX")"
    # shellcheck disable=SC2064 — expand workdir now so the trap is stable.
    trap "rm -rf '$workdir'" EXIT

    archive="$workdir/opengauss.tar.gz"
    info "Downloading pinned OpenGauss tree $OPENGAUSS_TREE..."
    curl -fsSL --retry 3 --retry-delay 2 -o "$archive" "$OPENGAUSS_ARCHIVE"

    actual="$(sha256_file "$archive")"
    if [[ "$actual" != "$OPENGAUSS_ARCHIVE_SHA256" ]]; then
        fail "OpenGauss archive checksum mismatch (expected $OPENGAUSS_ARCHIVE_SHA256, got $actual); refusing to install"
    fi

    mkdir -p "$workdir/src"
    tar -xzf "$archive" --strip-components=1 -C "$workdir/src"
    [[ -f "$workdir/src/scripts/install.sh" ]] || fail "pinned OpenGauss tree has no scripts/install.sh"

    actual="$(sha256_file "$workdir/src/scripts/install.sh")"
    if [[ "$actual" != "$OPENGAUSS_INSTALL_SH_SHA256" ]]; then
        fail "OpenGauss installer checksum mismatch (expected $OPENGAUSS_INSTALL_SH_SHA256, got $actual); refusing to install"
    fi

    mv "$workdir/src" "$GAUSS_SRC_DIR"
    ok "Pinned OpenGauss source verified at $GAUSS_SRC_DIR ($OPENGAUSS_COMMIT)."
}

if [[ -d "$GAUSS_SRC_DIR" ]]; then
    info "Directory $GAUSS_SRC_DIR exists; verifying the pinned revision..."
    verify_pin
else
    fetch_pinned_tree
fi

# Marker lives in GAUSS_SRC_DIR; write it after a fresh extraction too.
write_pin_file

if [[ "$VERIFY_ONLY" -eq 1 ]]; then
    bash -n "$GAUSS_SRC_DIR/scripts/install.sh"
    ok "Pinned OpenGauss tree and installer verified; not installing (--verify-only)."
    exit 0
fi

cd "$GAUSS_SRC_DIR"

info "Installing OpenGauss headlessly (--plain)..."
bash ./scripts/install.sh --plain

# The installer typically places the binary natively so it's globally available
ok "OpenGauss CLI successfully installed."
echo ""
echo "We recommend adding FEP_FORMAL_REQUIRE_GAUSS=1 to your FEP Lean environment."
echo ""
