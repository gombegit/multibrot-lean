/- Uniform genuine AKLS favorite first-child annuli in both members
of one actual recurrent principal pair. Neither a common combinatorial
nest nor an analytic Covering law is assumed in the conclusion. -/
module
public import GeneralMultibrot.ActualAKLSFavoriteModTransfer
public import GeneralMultibrot.TauCeti.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPairedFavoriteNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualAKLSPhysicalNestData GeneralMultibrot.ActualAKLSFavoriteModTransfer
namespace GeneralMultibrot.ActualAKLSPairedFavoriteBounds
set_option maxHeartbeats 4000000

/-- Two actual synchronized good nests have one positive eventual
uniform first-child modulus. All return maps are actual degree-d
polynomial iterates, not abstract sequences. -/
theorem actual_recurrent_paired_favorite_uniform_moduli {d n:ℕ} (hd:2 ≤ d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃V:ℕ→PrincipalState C R R', V 0=T ∧ (∀i,PairedFavoriteStep (V i) (V (i+1))) ∧
    ∃A:PhysicalFavoriteNest hd C.Ca.a (C.Ca.J C.x) R,
    ∃B:PhysicalFavoriteNest hd C.Cb.a (C.Cb.J C.y) R',
      A.depth=(fun i=>(V i).1) ∧ B.depth=A.depth ∧
      (∀i,(A.step i).r=(B.step i).r∧(A.step i).t=(B.step i).t) ∧
      ∃δ:ℝ,0<δ∧∃i₀:ℕ,∀i ≥ i₀,
        δ ≤ physicalMod (centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.depth i+1))
          (centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.depth i+1+(A.step i).r)) ∧
        δ ≤ physicalMod (centralPiece hd C.Cb.a (C.Cb.J C.y) R' (B.depth i+1))
          (centralPiece hd C.Cb.a (C.Cb.J C.y) R' (B.depth i+1+(B.step i).r)):=by
  obtain ⟨V,hVT,hF⟩:=actual_infinite_paired_favorite_nest hd T hRec hNP
  obtain ⟨A,B,hA,hB,hAB⟩:=actual_paired_favorite_physical_data hd hF
  obtain ⟨V₀,W,r,k,t,_,hK⟩:=actual_infinite_paired_kl_dynasty_nest hd T hRec hNP
  obtain ⟨N,M,hN,hM,hNM,δ,hδ,hMod⟩:=actual_paired_king_physical_data hd hK
  have hRecB(m:ℕ):∃j:ℕ,0 < j∧criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    obtain ⟨j,hj,hjA⟩:=hRec m
    have hTab:criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
      simpa only [centralPiece,criticalOrbit_zero] using T.2.tableau m 0 j
    exact ⟨j,hj,hTab.1 hjA⟩
  obtain ⟨L,hL⟩:=Real.smoothTransition.exists_forall_norm_deriv_le
  let K:=max 1 L
  have hK₁:1 ≤ K:=le_max_left _ _
  have hDer(x:ℝ):‖deriv Real.smoothTransition x‖ ≤ K:=(hL x).trans (le_max_right _ _)
  obtain ⟨δA,hδA,iA,hAMod⟩:=actual_favorite_uniform_mod_from_KL_with_L hK₁ hDer hd
    T.2.ha T.2.hx C.hDivA T.2.hR N A hRec hδ (fun i=>(hMod i).1)
  obtain ⟨δB,hδB,iB,hBMod⟩:=actual_favorite_uniform_mod_from_KL_with_L hK₁ hDer hd
    T.2.hb T.2.hy C.hDivB T.2.hS M B hRecB hδ (fun i=>(hMod i).2)
  refine ⟨V,hVT,hF,A,B,hA,hB,hAB,min δA δB,lt_min hδA hδB,max iA iB,?_⟩
  intro i hi
  exact ⟨(min_le_left _ _).trans (hAMod i ((le_max_left _ _).trans hi)),
    (min_le_right _ _).trans (hBMod i ((le_max_right _ _).trans hi))⟩

end GeneralMultibrot.ActualAKLSPairedFavoriteBounds
