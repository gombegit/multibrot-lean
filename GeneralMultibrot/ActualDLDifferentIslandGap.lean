/-
Step3 actual first different-island contact gap. There may be
infinitely many returns to the original compact island. Compact
first/last contact times select a literal smooth affine interval
whose interior avoids the entire finite inverse-island union.
-/
module
public import GeneralMultibrot.ActualDLSubcurveChain
public import GeneralMultibrot.ActualDLFilledCrossingWidth

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Actual compact first and last contact times, with no finiteness
assumption on visits to a given compact set. -/
theorem actual_different_island_gap_times {ι:Type*}[Finite ι] {g:ℝ→ℂ}
    (gc:Continuous g)(K:ι→Set ℂ)(hK:∀i,IsClosed (K i))
    (hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {i j:ι}(hne:i≠j){u v:ℝ}(huv:u<v)(hu:g u∈K i)(hv:g v∈K j):
    ∃k:ι,k≠i∧∃s t:ℝ,u≤s∧s<t∧t≤v∧g s∈K i∧g t∈K k∧
      ∀r∈Ioo s t,g r∉⋃k,K k:=by
  let L:=⋃k:{k:ι//k≠i},K k.val
  have hL:IsClosed L:=isClosed_iUnion_of_finite fun k:{k:ι//k≠i}=>hK k.val
  have hDL:Disjoint (K i) L:=by
    refine disjoint_left.2 fun z hz hzL=>?_
    obtain ⟨k,hk⟩:=mem_iUnion.1 hzL
    exact disjoint_left.1 (hDis k.2.symm) hz hk
  let B:=Icc u v∩g⁻¹'L
  have hBc:IsCompact B:=isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (hL.preimage gc)) inter_subset_left
  obtain ⟨t,ht,hmin⟩:=hBc.exists_isLeast ⟨v,⟨huv.le,le_rfl⟩,mem_iUnion.2 ⟨⟨j,hne.symm⟩,hv⟩⟩
  let A:=Icc u t∩g⁻¹'K i
  have hAc:IsCompact A:=isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter ((hK i).preimage gc)) inter_subset_left
  obtain ⟨s,hs,hmax⟩:=hAc.exists_isGreatest ⟨u,⟨le_rfl,ht.1.1⟩,hu⟩
  have hst:s<t:=lt_of_le_of_ne hs.1.2 (fun he=>disjoint_left.1 hDL hs.2 (he.symm ▸ ht.2))
  obtain ⟨k,hk⟩:=mem_iUnion.1 ht.2
  refine ⟨k.val,k.2,s,t,hs.1.1,hst,ht.1.2,hs.2,hk,?_⟩
  intro r hr hrK
  obtain ⟨l,hl⟩:=mem_iUnion.1 hrK
  by_cases he:l=i
  · exact (not_le_of_gt hr.1) (hmax ⟨⟨hs.1.1.trans hr.1.le,hr.2.le⟩,he ▸ hl⟩)
  · exact (not_le_of_gt hr.2) (hmin ⟨⟨hs.1.1.trans hr.1.le,hr.2.le.trans ht.1.2⟩,
      mem_iUnion.2 ⟨⟨l,he⟩,hl⟩⟩)

/-- Select the actual smooth crossing of the complement of all
finite inverse islands from the SAME source simple path. -/
theorem actual_different_island_affine_gap {ι:Type*}[Finite ι] {g:ℝ→ℂ}
    (gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    {U:Set ℂ}(gm:MapsTo g Ipar U)
    (K:ι→Set ℂ)(hK:∀i,IsClosed (K i))
    (hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {i j:ι}(hne:i≠j){u v:ℝ}(hu:0≤u)(huv:u<v)(hv:v≤1)
    (hgu:g u∈K i)(hgv:g v∈K j):
    ∃k:ι,k≠i∧∃(p q:ℂ)(β:Path p q)(βd:DifferentiableOn ℝ β.extend Ipar),
      p∈K i∧q∈K k∧q∉K i∧q∉U\(⋃k,K k)∧
      (∀r∈Ioo (0:I) 1,β r∈U\(⋃k,K k))∧
      Subcurve (smoothCurve g gd.continuousOn) (smoothCurve β.extend βd.continuousOn):=by
  obtain ⟨k,hki,s,t,hus,hst,htv,hgs,hgt,hNo⟩:=
    actual_different_island_gap_times gc K hK hDis hne huv hgu hgv
  let l:ℝ→ℝ:=fun r=>s+r*(t-s)
  have lc:Continuous l:=by dsimp [l];fun_prop
  have lm:MapsTo l Ipar (Ioo s t):=by
    intro r hr
    change s<s+r*(t-s)∧s+r*(t-s)<t
    exact ⟨lt_add_of_pos_right _ (mul_pos hr.1 (sub_pos.mpr hst)),by
      have h:=mul_lt_of_lt_one_left (sub_pos.mpr hst) hr.2
      linarith⟩
  have lm':MapsTo l Ipar Ipar:=fun r hr=>⟨(hu.trans hus).trans_lt (lm hr).1,(lm hr).2.trans_le (htv.trans hv)⟩
  obtain ⟨ld,hSub⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve
    gd (sub_ne_zero.mpr hst.ne') lm'
  let β:Path (g s) (g t):=⟨⟨fun r=>g (l r),(gc.comp lc).comp continuous_subtype_val⟩,
    by simp [l],by simp [l]⟩
  have hEq:EqOn β.extend (g∘l) Ipar:=by
    intro r hr
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    rfl
  have βd:DifferentiableOn ℝ β.extend Ipar:=ld.congr hEq
  have hβ:∀r∈Ioo (0:I) 1,β r∈U\(⋃k,K k):=fun r hr=>
    ⟨gm (lm' hr),hNo _ (lm hr)⟩
  have he:smoothCurve β.extend βd.continuousOn=smoothCurve (g∘l) ld.continuousOn:=
    smoothCurve_eqOn hEq
  exact ⟨k,hki,g s,g t,β,βd,hgs,hgt,fun h=>disjoint_left.1 (hDis hki) hgt h,
    fun h=>h.2 (mem_iUnion.2 ⟨k,hgt⟩),hβ,he.symm ▸ hSub⟩

end GeneralMultibrot.ActualDLRealAttachment
