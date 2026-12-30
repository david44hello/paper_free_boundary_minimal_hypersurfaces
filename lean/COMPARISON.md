# Comparing statements and proofs

[RegistryChallenge.lean](RegistryChallenge.lean) contains independent definitions and the statements with one open proof per declaration. It imports only Mathlib modules. [RegistrySolution.lean](RegistrySolution.lean) imports the proved library. [comparator.json](comparator.json) selects the theorems to compare. The comparison checks elaborated mathematical statements and their dependencies. The [guide](WHAT_TO_READ.md) describes the interpretation of the hypotheses in the paper.

## Standard run

Use Lean and Mathlib 4.37.1. In the directory of this file, with a local copy of the dependencies, run the following commands.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake exe cache get
lake --no-cache build
lake --no-cache comparator --config=comparator.json
```

This command uses Lean’s default kernel and the bundled nanoda.

Only a completed run establishes acceptance by both checkers. The warnings about open proofs in the challenge correspond to statements supplied for comparison. The solution library contains no such openings.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
