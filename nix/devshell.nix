{ inputs, self, ... }:
{
  perSystem =
    { pkgs, system, ... }:
    let
      math = inputs.math.packages.${system};
    in
    {
      checks.docs = pkgs.runCommand "check-theaetetus-docs" { } ''
        ${math.math-docs}/bin/math-docs check ${self}
        touch "$out"
      '';

      devShells.default = pkgs.mkShell {
        # elan manages the Lean toolchain named in lean-toolchain; curl and
        # git are what it reaches for when fetching one. Sage and PARI are the
        # lattice tools for recon/: genus enumeration, isometry, short vectors.
        packages = [
          math.math-docs
          math.blueprint
          math.verify
          pkgs.bubblewrap
          pkgs.curl
          pkgs.elan
          pkgs.git
          pkgs.nushell
          pkgs.pari
          pkgs.sage
          pkgs.uv
        ];

        shellHook = ''
          export ELAN_HOME="''${ELAN_HOME:-$HOME/.elan}"
          # Comparator looks up nanoda_bin on PATH. Elan has no proxy for it.
          if [ -f lean-toolchain ] && toolchain=$(lean --print-prefix); then
            export PATH="$PATH:$toolchain/bin"
          fi
        '';
      };
    };
}
