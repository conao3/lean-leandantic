{
  description = "leandantic: Pydantic-style validation for Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    treefmt-nix.inputs.nixpkgs.follows = "nixpkgs";
    leankeel.url = "github:conao3/rust-leankeel";
    leankeel.inputs.nixpkgs.follows = "nixpkgs";
    leankeel.inputs.flake-parts.follows = "flake-parts";
    leankeel.inputs.treefmt-nix.follows = "treefmt-nix";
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
          rootToolchain = pkgs.lib.strings.trim (builtins.readFile ./lean-toolchain);
          auditToolchain = pkgs.lib.strings.trim (builtins.readFile ./audit/lean-toolchain);
          expectedToolchain = "leanprover/lean4:v${pkgs.lean4.version}";
          checkedLean4 =
            assert pkgs.lib.assertMsg (
              rootToolchain == auditToolchain
            ) "lean-toolchain (${rootToolchain}) and audit/lean-toolchain (${auditToolchain}) must match";
            assert pkgs.lib.assertMsg (
              rootToolchain == expectedToolchain
            ) "lean-toolchain (${rootToolchain}) must match pkgs.lean4 (${expectedToolchain})";
            pkgs.lean4;
          leankeel = inputs.leankeel.packages.${system}.default.overrideAttrs { doCheck = false; };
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
            nativeBuildInputs = [ checkedLean4 ];
            doCheck = true;
            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR" LEAN_NUM_THREADS="$NIX_BUILD_CORES"
              lake build --wfail Leandantic Examples leandantic-demo leandantic_test
              runHook postBuild
            '';
            checkPhase = ''
              runHook preCheck
              export HOME="$TMPDIR" LEAN_NUM_THREADS="$NIX_BUILD_CORES"
              lake test
              runHook postCheck
            '';
            installPhase = ''
              runHook preInstall
              mkdir -p "$out/bin" "$out/share/leandantic"
              cp .lake/build/bin/leandantic-demo "$out/bin/"
              cp -r Leandantic Leandantic.lean lakefile.toml lake-manifest.json lean-toolchain README.md LICENSE "$out/share/leandantic/"
              runHook postInstall
            '';
            meta = {
              description = "Pydantic-style validation for Lean 4";
              license = pkgs.lib.licenses.asl20;
              mainProgram = "leandantic-demo";
            };
          };

          checks.default = config.packages.default;

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              checkedLean4
              pkgs.gnumake
              pkgs.python3
              leankeel
              config.treefmt.build.wrapper
            ];
          };

        };
    };
}
