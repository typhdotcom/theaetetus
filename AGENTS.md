# Theaetetus

Read `README.md` first for the overview, headline results, open frontier,
and build commands. Topic guides live in `docs/`.

Ground rules:

- Zero `sorry`, zero `axiom` declarations; `lake build` green is
  the only definition of done (`nu tasks.nu check`).
- The root module `Theaetetus.lean` is the map: every module is
  imported there under a one-line section comment, in logical
  order. New modules join that list; no markdown duplicates it —
  the compiled import list is the only index.
- Vocabulary is arithmetic and information-theoretic — defect,
  carrier, resolution, tower, pairing, complexity.
- Where a desired statement fails, keep the counterexample as a
  theorem.
- References are one-way: prose may cite Lean names; Lean never
  cites prose. No README sections, doc paths, or Q-numbers in
  docstrings or comments — state the mathematics and cite theorem
  names only.

## Documentation

In the development shell, edit marked findings in `docs/Blueprint.lean`
and run `math-blueprint --update`. Run `math-docs update` to refresh
Lean links, comparator configuration, and finding locations. After
building the library, `math-docs check --built` checks links against Lean
and `math-verify` checks the headline proofs.
