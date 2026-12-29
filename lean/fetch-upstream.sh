#!/bin/sh
# Fetch the author's formal proof library (J. Brukhman, github.com/jbrukh/thomasse-path-conjecture)
# at the pinned commit into ./vendor-thomasse. It is not copied into this repository:
# the upstream repository carries no license, so we reference it instead of redistributing it.
set -eu
cd "$(dirname "$0")"
COMMIT="$(cat vendor-thomasse/UPSTREAM_COMMIT)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
git clone -q https://github.com/jbrukh/thomasse-path-conjecture "$TMP/upstream"
git -C "$TMP/upstream" checkout -q "$COMMIT"
cp -R "$TMP/upstream/lean/." vendor-thomasse/
echo "$COMMIT" > vendor-thomasse/UPSTREAM_COMMIT
echo "vendor-thomasse/ populated from upstream commit $COMMIT"
