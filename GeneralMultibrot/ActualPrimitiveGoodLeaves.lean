/- The actual primitive canonical horizontal leaves, almost everywhere
in their true transverse measure, have finitely many physical source
boundary contacts on the ENTIRE open height interval. Endpoint
collars of the genuine compact phase sets eliminate accumulation at
0 and 1. This derives rather than assumes finite-contact source
walks, without using an inverse-cover flow in place of inclusion. -/
module
public import GeneralMultibrot.ActualPrimitiveSourceContours
public import GeneralMultibrot.ActualPrimitiveRectangleContacts
public import GeneralMultibrot.CanonicalMeasuredFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveClosedSourceArch GeneralMultibrot.ActualPrimitiveSourceContours
open GeneralMultibrot.ActualPrimitiveRectangleContacts GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitiveGoodLeaves
set_option maxHeartbeats 3500000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}
local notation "N₀" => τ*p
local notation "F₀" => (criticalIter d c)^[N₀]

/-- Literal boundary-contact condition, with all source disks and the
outer physical complement included. -/
def sourceContact (O:Outer M)(z:ℂ):Prop:=
  (∃Y:M.level N₀,z∈frontier Y.val)∨z∈frontier (F₀ ⁻¹' O.U)

/-- Being in the *interior* of one actual source island excludes
contacts with all boundaries. -/
theorem actual_source_interior_no_contact (O:Outer M)(hd:2≤d)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    {Y:M.level N₀}{z:ℂ}(hz:z∈Y.val):¬sourceContact (τ:=τ) O z:=by
  have hYo:IsOpen Y.val:=by
    obtain ⟨i,x,hx,hY⟩:=Y.property
    rw [hY];exact (M.pre_open hd N₀ i).connectedComponentIn
  intro h
  rcases h with ⟨Y',hz'⟩|h
  · by_cases hEq:Y=Y'
    · subst Y';exact hz'.2 (hYo.interior_eq.symm ▸ hz)
    · exact disjoint_left.1 (actual_level_closed_disjoint (τ:=τ) hd hJ hClosed hEq) (subset_closure hz) (frontier_subset_closure hz')
  · obtain ⟨i,x,hx,hY⟩:=Y.property
    have hPre:z∈M.pre N₀ i:=connectedComponentIn_subset _ _ (hY ▸ hz)
    have hV:z∈F₀ ⁻¹' O.U:=O.inside i hPre
    exact h.2 (((O.Uopen.preimage (iterate_holo d c N₀).continuous).interior_eq).symm ▸ hV)

/-- Given the actual verified same-system contour family, every
positive horizontal rectangle has a measurable null set of bad
transverse parameters. For every other parameter all source-island
boundary contacts are finite, with genuine endpoint neighborhoods
inside the corresponding PRIMARY physical inverse components. -/
theorem actual_horizontal_good_leaves (O:Outer M)(hd:2≤d)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    {K:Fin p→Set ℂ}(hK:∀i:ZMod p,M.K i=K (phase i))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)
    {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
    {r:ℕ}(Q:Fin r→ℝ→ℂ)(hQd:∀i t,DifferentiableAt ℝ (Q i) t)
    (hQsrc:∀Y:M.level N₀,frontier Y.val⊆⋃i,Q i '' Icc 0 1)
    (hQout:frontier (F₀ ⁻¹' O.U)⊆⋃i,Q i '' Icc 0 1)
    (k:Fin m)(i j:ZMod p)(hi:(a k).e=some (phase i))(hj:(a k).f=some (phase j)):
    ∃E:Set ℝ,MeasurableSet E∧volume E=0∧∀x∈Ioo 0 (D.X k),x∉E→
      (∃ε:ℝ,0<ε∧∀y:ℝ,y∈Ioo 0 ε→D.q k ((x:ℂ)+(y:ℂ)*I)∈M.primary N₀ i)∧
      (∃b:ℝ,b<1∧∀y:ℝ,y∈Ioo b 1→D.q k ((x:ℂ)+(y:ℂ)*I)∈M.primary N₀ j)∧
      {y∈Ioo (0:ℝ) 1|sourceContact (τ:=τ) O (D.q k ((x:ℂ)+(y:ℂ)*I))}.Finite:=by
  obtain ⟨E,hE,hFin⟩:=actual_finite_rectangle_contour_contacts (D.rect.hol k) (D.rect.inj k) Q hQd
  let B:=toMeasurable volume E
  refine ⟨B,measurableSet_toMeasurable _ _,(measure_toMeasurable (μ:=volume) E).trans hE,?_⟩
  intro x hx hxB
  have hxE:x∉E:=fun hh=>hxB (subset_toMeasurable volume E hh)
  have hPopen(l:ZMod p):IsOpen (M.primary N₀ l):=(M.pre_open hd N₀ _).connectedComponentIn
  have hPN(l:ZMod p):M.primary N₀ l∈𝓝ˢ (K (phase l)):=
    (hPopen l).mem_nhdsSet.mpr (by rw [←hK l];exact M.core_primary N₀ l)
  have hStart:=D.start k x hx (M.primary N₀ i) (by rw [hi];exact hPN i)
  have hFinish:=D.finish k x hx (M.primary N₀ j) (by rw [hj];exact hPN j)
  obtain ⟨ε,hε,hεsub⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hStart
  obtain ⟨b,hb,hbsub⟩:=mem_nhdsLT_iff_exists_Ioo_subset.1 hFinish
  have hb1:b<1:=hb
  refine ⟨⟨ε,hε,fun y hy=>hεsub hy⟩,⟨b,hb,fun y hy=>hbsub hy⟩,?_⟩
  let l:=min (ε/2) (1/4)
  let u:=max ((b+1)/2) (3/4)
  have hl:0<l:=lt_min (half_pos hε) (by norm_num)
  have hlu:l<ε:=(min_le_left _ _).trans_lt (half_lt_self hε)
  have hu:u<1:=max_lt (by linarith [hb1]) (by norm_num)
  have hub:b<u:=(show b<(b+1)/2 by linarith [hb1]).trans_le (le_max_left _ _)
  have hL:=hFin x hx hxE l u hl hu
  apply hL.subset
  intro y hy
  have hLow:l≤y:=by
    by_contra! h
    have hMem:=hεsub ⟨hy.1.1,h.trans hlu⟩
    exact actual_source_interior_no_contact O hd hJ hClosed
      (Y:=⟨M.primary N₀ i,M.primary_mem N₀ i⟩) hMem hy.2
  have hHigh:y≤u:=by
    by_contra! h
    have hMem:=hbsub ⟨hub.trans h,hy.1.2⟩
    exact actual_source_interior_no_contact O hd hJ hClosed
      (Y:=⟨M.primary N₀ j,M.primary_mem N₀ j⟩) hMem hy.2
  refine ⟨⟨hLow,hHigh⟩,?_⟩
  have hQ:D.q k ((x:ℂ)+(y:ℂ)*I)∈⋃i,Q i '' Icc 0 1:=by
    rcases hy.2 with ⟨Y,hY⟩|hY
    · exact hQsrc Y hY
    · exact hQout hY
  exact mem_iUnion.1 hQ

end GeneralMultibrot.ActualPrimitiveGoodLeaves
