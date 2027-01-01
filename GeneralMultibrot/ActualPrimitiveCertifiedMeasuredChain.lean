/- Genuine measured source Borel atlas with exact raw physical bridge certificates and finite point exclusion. -/
module
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import GeneralMultibrot.CanonicalMeasuredFamily
public import GeneralMultibrot.ActualPrimitiveGoodLeaves
public import GeneralMultibrot.ActualPrimitiveMeasuredSourceProvider
public import GeneralMultibrot.ActualPrimitiveRawBridgeChain
@[expose] public section
section
/- Exact source draft ActualPrimitiveLeafFiniteAvoidance.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualPrimitiveLeafFiniteAvoidance
set_option maxHeartbeats 1500000
variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable {H:Sys Y N P h}{m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)

/-- A literal plane point meets at most one transverse coordinate of
one genuine embedded rectangle. This includes possible critical-value
preimages of the factor map, but imposes no condition on other leaves. -/
theorem actual_point_bad_transverse_subsingleton (j:Fin m)(z:ℂ):
    {x∈Ioo (0:ℝ) (D.X j)|∃t∈Ioo (0:ℝ) 1,D.q j ((x:ℂ)+(t:ℂ)*I)=z}.Subsingleton:=by
  intro x hx y hy
  obtain ⟨t,ht,hT⟩:=hx.2
  obtain ⟨u,hu,hU⟩:=hy.2
  have h1:((x:ℂ)+(t:ℂ)*I)∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j):=GeneralMultibrot.CanonicalQuadCore.bx_pt hx.1 ht
  have h2:((y:ℂ)+(u:ℂ)*I)∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j):=GeneralMultibrot.CanonicalQuadCore.bx_pt hy.1 hu
  have he:=D.rect.inj j h1 h2 (hT.trans hU.symm)
  simpa using congrArg Complex.re he

/-- A finite forbidden physical set has a finite exceptional transverse
set, hence a measurable null exceptional set. -/
theorem actual_finite_bad_transverse (j:Fin m){Z:Set ℂ}(hZ:Z.Finite):
    ∃B:Set ℝ,B.Finite∧MeasurableSet B∧volume B=0∧∀x∈Ioo (0:ℝ) (D.X j),x∉B→
      ∀t∈Ioo (0:ℝ) 1,D.q j ((x:ℂ)+(t:ℂ)*I)∉Z:=by
  classical
  let E:ℂ→Set ℝ:=fun z=>{x∈Ioo (0:ℝ) (D.X j)|∃t∈Ioo (0:ℝ) 1,D.q j ((x:ℂ)+(t:ℂ)*I)=z}
  let B:Set ℝ:=⋃z∈hZ.toFinset,E z
  have hB:B.Finite:=hZ.toFinset.finite_toSet.biUnion (fun z hz=>(actual_point_bad_transverse_subsingleton D j z).finite)
  refine ⟨B,hB,hB.measurableSet,hB.measure_zero volume,?_⟩
  intro x hx hX t ht hz
  exact hX (mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨hZ.mem_toFinset.2 hz,hx,t,ht,rfl⟩⟩)
end GeneralMultibrot.ActualPrimitiveLeafFiniteAvoidance
end

section
/- Exact source draft ActualPrimitiveCertifiedMeasuredSource.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalLeafRealization
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveGoodLeaves GeneralMultibrot.ActualPrimitiveIndexedArch
open GeneralMultibrot.ActualPrimitiveSourceContours GeneralMultibrot.ActualPrimitiveMeasuredInclusion
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveCanonicalRetainedLeaf
open GeneralMultibrot.ActualPrimitiveNormalizedLeaf GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitiveWalkBaseAssembly GeneralMultibrot.ActualPrimitiveFiniteFarCutoff
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitiveMeasuredWalkProvider GeneralMultibrot.ActualPrimitiveCanonicalCertifiedLeaf
open GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk GeneralMultibrot.ActualPrimitiveLeafFiniteAvoidance
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualPrimitiveCertifiedMeasuredSource
set_option maxHeartbeats 4500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}(O:Outer M)(hd:2≤d)
local notation "n"=>τ*p
local notation "F₀"=>(criticalIter d c)^[n]
variable {K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)
    (L:LowSystem H)(C:PhysicalHoles O.U K)
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable {q:ℕ}(e:Fin q≃M.level (τ*p))
local notation "Uₙ"=>F₀ ⁻¹' O.U
variable {Pₛ:Option (Fin q)→ℂ→ℂ}{hₛ:Option (Fin q)→ℝ}
variable (Hₛ:Sys (((criticalIter d c)^[τ*p]) ⁻¹' O.U \ ⋃i:Fin q,closure (e i).val)
    (physicalF (((criticalIter d c)^[τ*p]) ⁻¹' O.U) (fun i:Fin q=>closure (e i).val)) Pₛ hₛ)
    (Ex:EndExhaustion (U:=((criticalIter d c)^[τ*p]) ⁻¹' O.U) (K:=fun i:Fin q=>closure (e i).val) Pₛ hₛ)
variable (Lₛ:LowSystem Hₛ)

/-- The exact same measured WalkData with its standard Borel leaf atlas,
all raw skipped-interval bridge witnesses, and optional finite physical
point exclusion (needed for lifting through the regular Galois factor). -/
structure CertifiedMeasuredData (Z:Set ℂ) where
  Ebad:Fin m→Set ℝ
  Em:∀k,MeasurableSet (Ebad k)
  En:∀k,volume (Ebad k)=0
  J₀:Finset (Fin m)
  Jexact:J₀=Finset.univ.filter (fun j=>(a j).e≠none∧(a j).f≠none)
  data:WalkData O hd H D e
  coord:data.Leaf≃↥(goodHorizontal D.X J₀ Ebad)
  coord_meas:Measurable coord
  coord_inv_meas:Measurable coord.symm
  μ_coord:Measure.map coord data.μ=(lm D.X).comap Subtype.val
  [borel:StandardBorelSpace data.Leaf]
  A:Arch ℂ (Option (Fin q))
  hA:∀j,A.isle j=endBoundary Uₙ (fun i:Fin q=>closure (e i).val) j
  cert:∀ℓ:data.Leaf,CertifiedWalk A (U:=Uₙ) (K:=fun i:Fin q=>closure (e i).val)
    (e ⁻¹' range ((M.actualTower hd).prim n)) (data.g ℓ) (primaryIndex (τ:=τ) hd e data.start ℓ)
  same:∀ℓ,(cert ℓ).W=data.W ℓ
  leaf_eq:∀ℓ,data.g ℓ=leaf D (coord ℓ).val.1 (coord ℓ).val.2
  source_mark:∀ℓ,(a (coord ℓ).val.1).e=some (phase (data.start ℓ))
  avoid:∀ℓ t,t∈Ioo (0:ℝ) 1→ data.g ℓ t∉Z
  finite_contact:∀ℓ,{t∈Ioo (0:ℝ) 1|sourceContact (τ:=τ) O (data.g ℓ t)}.Finite

attribute [instance] CertifiedMeasuredData.borel

variable (hc:c∈multibrotSet d)(hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U)
    (hK:∀i:ZMod p,M.K i=K (phase i))
    (hKconn:∀i,IsPreconnected (K i))(hKfull:∀i,IsPreconnected (K i)ᶜ)(hKnon:∀i,(K i).Nontrivial)
variable {y:ℕ}(Q:Fin y→ℝ→ℂ)(hQd:∀i t,DifferentiableAt ℝ (Q i) t)
    (hQsrc:∀Y:M.level (τ*p),frontier Y.val⊆⋃i,Q i '' Icc 0 1)
    (hQout:frontier (((criticalIter d c)^[τ*p]) ⁻¹' O.U)⊆⋃i,Q i '' Icc 0 1)

include L C Ex Lₛ hc hO hJ hClosed hSub hK hKconn hKfull hKnon hQd hQsrc hQout in
theorem actual_certified_measured_walk_data
    (Pbuf:PrimaryBuffer O hd (K:=K) e Hₛ Lₛ){Z:Set ℂ}(hZ:Z.Finite)
    (hXY:physicalDomain Uₙ (fun i:Fin q=>closure (e i).val)⊆physicalDomain O.U K):Nonempty (CertifiedMeasuredData O hd H D e Z):=by
  classical
  let J₀:Finset (Fin m):=Finset.univ.filter fun j=>(a j).e≠none∧(a j).f≠none
  have hMarks(j:Fin m)(hj:j∈J₀):
      ∃i k:ZMod p,(a j).e=some (phase i)∧(a j).f=some (phase k):=by
    have hh: (a j).e≠none∧(a j).f≠none:=(Finset.mem_filter.1 hj).2
    cases he:(a j).e with
    |none=>exact False.elim (hh.1 he)
    |some i=>
      cases hf:(a j).f with
      |none=>exact False.elim (hh.2 hf)
      |some k=>exact ⟨ZMod.finEquiv p i,ZMod.finEquiv p k,by simp [phase],by simp [phase]⟩
  let i₀:Fin m→ZMod p:=fun j=>if hj:j∈J₀ then (hMarks j hj).choose else 0
  let i₁:Fin m→ZMod p:=fun j=>if hj:j∈J₀ then (hMarks j hj).choose_spec.choose else 0
  have hm0(j:Fin m)(hj:j∈J₀):(a j).e=some (phase (i₀ j)):=by simp only [i₀,hj,dif_pos];exact (hMarks j hj).choose_spec.choose_spec.1
  have hm1(j:Fin m)(hj:j∈J₀):(a j).f=some (phase (i₁ j)):=by simp only [i₁,hj,dif_pos];exact (hMarks j hj).choose_spec.choose_spec.2
  have hGood(j:Fin m):∃E:Set ℝ,MeasurableSet E∧volume E=0∧
      ∀x∈Ioo (0:ℝ) (D.X j),x∉E→j∈J₀→
        {t∈Ioo (0:ℝ) 1|sourceContact (τ:=τ) O (leaf D j x t)}.Finite:=by
    by_cases hj:j∈J₀
    · obtain ⟨E,hEm,hEn,hE⟩:=actual_horizontal_good_leaves (τ:=τ) O hd hJ hClosed hK H D Q hQd hQsrc hQout
        j (i₀ j) (i₁ j) (hm0 j hj) (hm1 j hj)
      exact ⟨E,hEm,hEn,fun x hx hh _=>(hE x hx hh).2.2⟩
    · exact ⟨∅,MeasurableSet.empty,measure_empty,fun _ _ _ h=>False.elim (hj h)⟩
  choose Econtact hEcm hEcn hFinite using hGood
  choose Eforward hEfFin hEfm hEfn hAvoid using fun j=>actual_finite_bad_transverse D j hZ
  let Ebad:Fin m→Set ℝ:=fun j=>Econtact j∪Eforward j
  have hEm(j:Fin m):MeasurableSet (Ebad j):=(hEcm j).union (hEfm j)
  have hEn(j:Fin m):volume (Ebad j)=0:=measure_union_null (hEcn j) (hEfn j)
  let S:=goodHorizontal D.X J₀ Ebad
  let μ:Measure S:=(lm D.X).comap Subtype.val
  have hX(j:Fin m):0≤D.X j:=by rw [D.width_eq];exact le_max_left _ _
  obtain ⟨hSm,hSl,hμ,hNA,hMass⟩:=actual_good_horizontal_mass hX J₀ Ebad hEm hEn
  letI:IsFiniteMeasure μ:=hμ
  have hLeaf(ℓ:S):ℓ.val.1∈J₀∧ℓ.val.2∈Ioo (0:ℝ) (D.X ℓ.val.1)∧ℓ.val.2∉Ebad ℓ.val.1:=by
    obtain ⟨j,hj,hx⟩:=mem_iUnion₂.1 ℓ.property
    have he:ℓ.val.1=j:=hx.1
    rw [he];exact ⟨hj,hx.2.1,hx.2.2⟩
  let start:S→ZMod p:=fun ℓ=>i₀ ℓ.val.1
  let finish:S→ZMod p:=fun ℓ=>i₁ ℓ.val.1
  let g:S→ℝ→ℂ:=fun ℓ=>leaf D ℓ.val.1 ℓ.val.2
  obtain ⟨A,hA,hContact⟩:=actual_indexed_source_arch (τ:=τ) O hd hc hO hJ hClosed hSub e
  have hCore(i:ZMod p):K (phase i)⊆M.primary n i:=by rw [←hK i];exact M.core_primary _ _
  have hPrim(i:ZMod p):IsOpen (M.primary n i):=(M.pre_open hd _ _).connectedComponentIn
  have hWalk(ℓ:S):Nonempty (CertifiedWalk A (U:=Uₙ) (K:=(fun i:Fin q=>closure (e i).val))
      (e ⁻¹' range ((M.actualTower hd).prim n)) (g ℓ) (primaryIndex (τ:=τ) hd e start ℓ)):=by
    let i:=start ℓ
    let k:=finish ℓ
    let j₀:=e.symm ((M.actualTower hd).prim n i)
    let j₁:=e.symm ((M.actualTower hd).prim n k)
    have hj₀:j₀∈e ⁻¹' range ((M.actualTower hd).prim n):=by rw [mem_preimage];dsimp [j₀];rw [e.apply_symm_apply];exact mem_range_self i
    have hj₁:j₁∈e ⁻¹' range ((M.actualTower hd).prim n):=by rw [mem_preimage];dsimp [j₁];rw [e.apply_symm_apply];exact mem_range_self k
    have heq:j₀=j₁→phase i=phase k:=by
      intro hEq
      have hh:e j₀=e j₁:=congrArg e hEq
      dsimp [j₀,j₁] at hh
      rw [e.apply_symm_apply,e.apply_symm_apply] at hh
      exact congrArg phase (M.primary_inj n (congrArg Subtype.val hh))
    have hV:M.primary n i⊆A.isle (some j₀):=by rw [hA];change M.primary n i⊆closure (e j₀).val;dsimp [j₀];rw [e.apply_symm_apply];exact subset_closure
    have hW:M.primary n k⊆A.isle (some j₁):=by rw [hA];change M.primary n k⊆closure (e j₁).val;dsimp [j₁];rw [e.apply_symm_apply];exact subset_closure
    have hIsle:A.isle (some j₀)∩physicalDomain O.U K⊆Pbuf.B i\K (phase i):=by
      rw [hA];change closure (e j₀).val∩physicalDomain O.U K⊆_
      dsimp [j₀];rw [e.apply_symm_apply]
      exact fun z hz=>⟨Pbuf.fine i hz.1,fun hh=>hz.2.2 (mem_iUnion.2 ⟨phase i,hh⟩)⟩
    have hNo:Disjoint (K (phase i)) (physicalDomain O.U K):=disjoint_left.2 fun z hz hz' => hz'.2 (mem_iUnion.2 ⟨phase i,hz⟩)
    exact actual_canonical_certified_leaf H L C C.openDomain D A hA Hₛ Lₛ Ex
      (e ⁻¹' range ((M.actualTower hd).prim n)) ℓ.val.1 (hLeaf ℓ).2.1 (hm0 _ (hLeaf ℓ).1) (hm1 _ (hLeaf ℓ).1)
      hj₀ hj₁ heq (M.primary n i) (M.primary n k) (hPrim i) (hPrim k) (hCore i) (hCore k) hV hW
      (hContact (g ℓ) (hFinite ℓ.val.1 ℓ.val.2 (hLeaf ℓ).2.1 (fun h=>(hLeaf ℓ).2.2 (Or.inl h)) (hLeaf ℓ).1))
      hXY (Pbuf.B i) (Pbuf.openB i) (Pbuf.simply i) (Pbuf.bounded i)
      (C.compact _) (hKconn _) (hKfull _) (hKnon _) (Pbuf.core i) (Pbuf.annulus i) hNo hIsle (Pbuf.sourceLow i)
  let Cert:∀ℓ:S,CertifiedWalk A (U:=Uₙ) (K:=(fun i:Fin q=>closure (e i).val)) (e ⁻¹' range ((M.actualTower hd).prim n)) (g ℓ) (primaryIndex (τ:=τ) hd e start ℓ):=
    fun ℓ=>(hWalk ℓ).some
  let W:∀ℓ:S,PhysicalWalk (U:=Uₙ) (K:=(fun i:Fin q=>closure (e i).val)) (e ⁻¹' range ((M.actualTower hd).prim n)) (g ℓ) (primaryIndex (τ:=τ) hd e start ℓ):=
    fun ℓ=>(Cert ℓ).W
  obtain ⟨F,hPS,_⟩:=actual_physical_source_domain_flow D hSm hSl
    ((O.Uopen.preimage (iterate_holo d c n).continuous).measurableSet)
  have hMass':μ.real univ=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j:=by
    rw [hMass];apply Finset.sum_congr rfl;intro j _
    by_cases hj:j∈J₀
    · have hh: (a j).e≠none∧(a j).f≠none:=(Finset.mem_filter.1 hj).2
      simp [hj,hh]
    · have hh: (a j).e=none∨(a j).f=none:=by
        by_contra! h
        exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩)
      simp [hj,hh]
  let F':GeneralMultibrot.PrimitiveQuantitative.Flow μ (volume.restrict Uₙ) (ENNReal.ofReal (1:ℝ)) :=
    ⟨F.pos,F.speed,F.pos_meas,F.speed_meas,fun S hS=>by simpa only [ENNReal.ofReal_one] using F.area_le S hS⟩
  let T:WalkData O hd H D e:=by
    refine {
      Leaf := S
      mLeaf := inferInstance
      μ := μ
      finμ := inferInstance
      noatom := hNA
      start := start
      g := g
      W := W
      mass := hMass'
      smooth := ?_
      smooth_deriv := ?_
      flow := F'
      pos := ?_
      vel := ?_ }
    · intro ℓ t ht
      exact ((actual_leaf_smooth D ℓ.val.1 (hLeaf ℓ).2.1).1 t ht).differentiableAt.differentiableWithinAt
    · intro ℓ
      exact ((actual_leaf_smooth D ℓ.val.1 (hLeaf ℓ).2.1).2).congr
        (fun t ht=>((actual_leaf_smooth D ℓ.val.1 (hLeaf ℓ).2.1).1 t ht).deriv)
    · intro ℓ t ht hU
      exact (hPS ℓ t ht hU).1
    · intro ℓ t ht hU
      have hV:=((actual_leaf_smooth D ℓ.val.1 (hLeaf ℓ).2.1).1 t ht).deriv
      have hS:= (hPS ℓ t ht hU).2
      rw [show deriv (g ℓ) t=_ from hV]
      have hI:‖Complex.I‖ₑ=1:=by rw [←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one]
      rw [eNorm_mul,hI,one_mul]
      exact hS
  letI:StandardBorelSpace S:=hSm.standardBorel
  refine ⟨{
    Ebad := Ebad
    Em := hEm
    En := hEn
    J₀ := J₀
    Jexact := rfl
    data := T
    coord := Equiv.refl _
    coord_meas := measurable_id
    coord_inv_meas := measurable_id
    μ_coord := Measure.map_id
    borel := inferInstance
    A := A
    hA := hA
    cert := Cert
    same := fun _=>rfl
    leaf_eq := fun _=>rfl
    source_mark := fun ℓ=>hm0 _ (hLeaf ℓ).1
    avoid := ?_
    finite_contact := ?_ }⟩
  · intro ℓ t ht
    exact hAvoid ℓ.val.1 ℓ.val.2 (hLeaf ℓ).2.1 (fun h=>(hLeaf ℓ).2.2 (Or.inr h)) t ht
  · intro ℓ
    exact hFinite ℓ.val.1 ℓ.val.2 (hLeaf ℓ).2.1 (fun h=>(hLeaf ℓ).2.2 (Or.inl h)) (hLeaf ℓ).1

end GeneralMultibrot.ActualPrimitiveCertifiedMeasuredSource
end
