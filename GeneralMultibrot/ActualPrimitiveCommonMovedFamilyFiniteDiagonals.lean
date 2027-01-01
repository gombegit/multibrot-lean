/- On the SAME common moved projector family, all finitely selected
actual incoming branches and one reference seed have genuine high
own-class identities cofinally. The only changes are strict index
subsequences; all actual coefficient and cutoff data are retained. -/
module
public import GeneralMultibrot.ActualPrimitiveReindexCommonMovedFamily
public import GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveReindexCommonMovedFamily
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
open GeneralMultibrot.ActualPrimitiveMovingProjectionOwnClassHigh
namespace GeneralMultibrot.ActualPrimitiveCommonMovedFamilyFiniteDiagonals
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_common_moved_family_finite_diagonals
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hll:Tendsto labels atTop (𝓝 y))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}(S:CanonicalBoundaryChart d y H X q₀)
    (M:CommonMovedFamily hd S labels)
    {q:I→ℕ→Tan d (cap d y H S.s)}
    (hq:∀i,Tendsto (q i) atTop (𝓝 (tanRestrict S.sub q₀)))
    (T:∀i,IncomingBranch d hd y labels H (cap d y H S.s) (q i))
    (hRoom:∀i w,w∈closure (cap d y H S.e)→
      Real.exp (matedGreen d y (T i).H₁ w)<Real.exp ((T i).ξ)∧
      Real.exp (matedGreen d y H w)<(T i).t):
    ∃φ:ℕ→ℕ,StrictMono φ∧∃M':CommonMovedFamily hd S (labels∘φ),
      (∀ᶠ j in atTop,∀i:I,
        q i (φ j)∈ball (tanRestrict S.sub q₀) M'.r∧
        M'.g j (q i (φ j))=tanRestrict S.P.sub (q i (φ j))∧
        ∀z,S.c/(d:ℝ)<greenPotential d (labels (φ j)) z→
          S.P.Φ (q i (φ j)) (H (cross d hd (labels (φ j)) y z))=
            M'.u (j,q i (φ j))*(M'.D (j,q i (φ j)) (M'.R j z)-M'.D (j,q i (φ j)) (M'.R j 0)))∧
      (∀ᶠ j in atTop,M'.pbase j∈ball (tanRestrict S.sub q₀) M'.r∧
        M'.g j (M'.pbase j)=tanRestrict S.P.sub (M'.pbase j)∧
        ∀z,S.c/(d:ℝ)<greenPotential d (labels (φ j)) z→
          S.P.Φ (M'.pbase j) (H (cross d hd (labels (φ j)) y z))=
            M'.u (j,M'.pbase j)*(M'.D (j,M'.pbase j) (M'.R j z)-M'.D (j,M'.pbase j) (M'.R j 0))):=by
  classical
  letI:Fintype I:=Fintype.ofFinite I
  have hAll:∀ᶠ j in atTop,M.pbase j∈ball (tanRestrict S.sub q₀) M.r∧
      ∀i:I,q i j∈ball (tanRestrict S.sub q₀) M.r:=
    (M.baseLim.eventually_mem (ball_mem_nhds _ M.rPos)).and
      (eventually_all.2 (fun i=>(hq i).eventually_mem (ball_mem_nhds _ M.rPos)))
  obtain ⟨N,hN⟩:=eventually_atTop.1 hAll
  let ν:ℕ→ℕ:=fun j=>j+N
  have hν:StrictMono ν:=fun i j hij=>by dsimp[ν];omega
  let M₁:=reindex_common_moved_family M ν hν
  let T₁(i:I):=reindex_incoming_branch (T i) ν hν
  have hAll₁:∀j,M₁.pbase j∈ball (tanRestrict S.sub q₀) M₁.r∧
      ∀i:I,q i (ν j)∈ball (tanRestrict S.sub q₀) M₁.r:=fun j=>hN (ν j) (by dsimp[ν];omega)
  obtain ⟨ψ,hψ,hGood⟩:=actual_finite_incoming_recenter_high hd hy
    (fun j=>hl (ν j)) (hll.comp hν.tendsto_atTop) hH hH0 (S.base.mono subset_closure)
    S.aPos S.lower S.aH S.hB S.bC S.aCd S.cde S.eh S.low S.plateau S.high S.P
    (fun i j=>q i (ν j)) (fun i j=>M₁.room ((hAll₁ j).2 i))
    (fun i=>(hq i).comp hν.tendsto_atTop) T₁ hRoom
    M₁.G0 M₁.RJ M₁.GExt M₁.Dsmall M₁.uLim M₁.g
    (fun i j=>M₁.data j (q i (ν j)) ((hAll₁ j).2 i))
  let φ:=ν∘ψ
  have hφ:StrictMono φ:=hν.comp hψ
  let M':=reindex_common_moved_family M₁ ψ hψ
  have hSeedRoom:∀j,M'.pbase j∈ball (tanRestrict S.sub q₀) M'.r:=
    fun j=>(hAll₁ (ψ j)).1
  have hConj:∀j z,M'.R j z∈cap d y H S.e→
      fn (M'.pbase j) (M'.R j z)=M'.R j (criticalIter d (labels (φ j)) z):=by
    intro j z hz
    rw[(M'.baseData j).2.2.2 (subset_closure (S.P.sub hz))]
    simp[conjugateIter,φ]
  have hSeed:=actual_moving_projector_own_class_on_diagonal_high hd hy
    (fun j=>hl (φ j)) (hll.comp hφ.tendsto_atTop) hH hH0 (S.base.mono subset_closure)
    S.aPos S.lower S.aH S.hB S.bC S.aCd S.cde S.eh S.low S.plateau S.high S.P
    (fun j=>M'.room (hSeedRoom j)) M'.baseLim
    M'.G0 M'.RJ M'.GExt M'.Dsmall M'.uLim
    (g:=fun j=>M'.g j (M'.pbase j)) (fun j=>M'.data j _ (hSeedRoom j))
    (fun j=>(M'.baseData j).1) (fun j=>(M'.baseData j).2.1) (fun j=>(M'.baseData j).2.2.1)
    M'.RJ M'.RI M'.GExt hConj
  refine ⟨φ,hφ,M',?_,?_⟩
  · filter_upwards[hGood] with j hj i
    exact ⟨(hAll₁ (ψ j)).2 i,(hj i).1,(hj i).2⟩
  · filter_upwards[hSeed] with j hj
    exact ⟨hSeedRoom j,hj.1,hj.2⟩
end GeneralMultibrot.ActualPrimitiveCommonMovedFamilyFiniteDiagonals
