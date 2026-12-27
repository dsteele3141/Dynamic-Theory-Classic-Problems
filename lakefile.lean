import Lake
open Lake DSL

package «Dynamic_Theory_Classic_Problems» where

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.34.1"

@[default_target]
lean_lib ClassicProblems where
  srcDir := "code/lean"
  globs := #[
    .one `CP1_RelTemperature,
    .one `CP2_TolmanUnruh,
    .one `CP3_ArrowOfTime,
    .one `CP4_EquivalencePrinciple,
    .one `CP5_RadiationReaction,
    .one `CP6_LandauerDemon,
    .one `CP7_GibbsParadox,
    .one `CP8_NeutrinoMass,
    .one `CP9_ProblemOfTime,
    .one `CP10_CosmologicalConstant,
    .one `CP11_StrongCP,
    .one `CP12_Hierarchy,
    .one `CP13_Baryogenesis,
    .one `CP14_DarkMatter,
    .one `CP16_WeylCurvature,
    .one `CP17_HeatConduction,
    .one `CP27_MeasurementProblem,
    .one `CP28_LaplaceDemon,
    .one `CP29_WignerFriend,
    .one `CP30_SchrodingerCat,
    .one `CP31_QuantumZeno
  ]
