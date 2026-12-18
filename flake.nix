{
  description = "leandantic: Pydantic-style validation for Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    leankeel.url = "github:conao3/rust-leankeel/a5815bf6a1432902444e14514e26b9421ea0a1f0";
    leankeel.inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      imports = [ inputs.treefmt-nix.flakeModule ];

      systems = [
        "x86_64-linux"
        "aarch64-darwin"
      ];

      perSystem =
        {
          pkgs,
          config,
          system,
          ...
        }:
        let
          leankeel = inputs.leankeel.packages.${system}.default;
          src = pkgs.lib.fileset.toSource {
            root = ./.;
            fileset = pkgs.lib.fileset.unions [
              ./lakefile.toml
              ./lake-manifest.json
              ./lean-toolchain
              ./Leandantic.lean
              ./Leandantic
              ./Tests.lean
              ./Tests
              ./Main.lean
              ./Examples
              ./Examples.lean
              ./README.md
              ./LICENSE
            ];
          };
        in
        {
          packages.default = pkgs.stdenv.mkDerivation {
            pname = "leandantic";
            inherit (builtins.fromTOML (builtins.readFile ./lakefile.toml)) version;
            inherit src;
            nativeBuildInputs = [ pkgs.lean4 ];
            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR" LEAN_NUM_THREADS="$NIX_BUILD_CORES"
              lake build --wfail Leandantic Examples leandantic-demo leandantic_test
              lake test
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p "$out/bin" "$out/share/leandantic"
              cp .lake/build/bin/leandantic-demo "$out/bin/"
              cp -r ./* "$out/share/leandantic/"
              runHook postInstall
            '';
            meta = {
              description = "Pydantic-style validation for Lean 4";
              license = pkgs.lib.licenses.asl20;
              mainProgram = "leandantic-demo";
            };
          };

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.lean4
              pkgs.gnumake
              pkgs.python3
              leankeel
              config.treefmt.build.wrapper
            ];
          };

        };
    };
}
