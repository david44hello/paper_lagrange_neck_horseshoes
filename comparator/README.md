# Comparing the Lean statements

The challenge imports the definitions only. Its eight proof holes mark the statements to compare. The solutions are in the `Neck` library. Comparator checks equality of the Lean statements and checks the proofs against the allowed axioms. Comparing the statements with the paper requires mathematical reading.

Run the following from the repository root after the ordinary build. These commands create a temporary copy and leave the source tree unchanged.

```bash
set -eu
work="$(mktemp -d)"
cp -R lean/. "$work/"
cp comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$work/"
cd "$work"
lake --no-cache comparator --config=comparator.json
```

The default comparison uses Lean 4.37.1. The additional checks used nanoda 0.4.31 from that toolchain and nanoda 0.4.32 as a separate executable, each selected as an external kernel in a copy of the configuration. The printed success message for the default run is `Your solution is okay!`.

To include the additional checkers bundled with the pinned Lean release, use `lake --no-cache comparator --paranoid --config=comparator.json` in the same temporary directory.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
