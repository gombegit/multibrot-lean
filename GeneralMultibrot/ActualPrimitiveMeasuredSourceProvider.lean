/- True fine physical source primary buffers and measured retained walks. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedSourceArch
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.ActualPrimitivePhysicalBaseFeatures
public import GeneralMultibrot.ActualPrimitiveGoodLeaves
public import GeneralMultibrot.ActualPrimitiveMeasuredInclusion
public import GeneralMultibrot.ActualPrimitiveWalkRecordAssembly
@[expose] public section
/- Exact original draft ActualPrimitiveEnlargedPrimary.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualLittleFillProperties
namespace GeneralMultibrot.ActualPrimitiveEnlargedPrimary
set_option maxHeartbeats 3000000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M M':Marked d p c}
local notation "N₀" => τ*p
local notation "F₀" => (criticalIter d c)^[N₀]

theorem actual_enlarged_primary (O:Outer M')(hd:2≤d)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hK:∀i:ZMod p,M.K i=M'.K i)
    (hB:∀i:ZMod p,closure (M.B i)⊆M'.B i)
    (i:ZMod p):
    let U:=M'.primary N₀ i
    closure (M.primary N₀ i)⊆U∧IsOpen U∧IsSimplyConnected U∧IsBounded U∧
      M.K i⊆U∧
      U\M.K i⊆physicalDomain O.U (fun j:Fin p=>M.K (ZMod.finEquiv p j)):=by
  intro U
  have hN:((N₀:ℕ):ZMod p)=0:=by push_cast;simp
  have hOld:MapsTo F₀ (M.primary N₀ i) (M.B i):=by
    have h:=M.primary_pre N₀ i
    rw [hN,add_zero] at h
    exact h
  have hCore:M.K i⊆U:=by rw [hK i];exact M'.core_primary N₀ i
  have hPre:closure (M.primary N₀ i)⊆M'.pre N₀ (i+(N₀:ZMod p)):=by
    have hh:closure (M.primary N₀ i)⊆M'.pre N₀ i:=fun z hz=>hB i ((hOld.closure (iterate_holo d c N₀).continuous) hz)
    simpa [hN,Nat.cast_mul] using hh
  have hNewPoint:M'.point i∈closure (M.primary N₀ i):=
    subset_closure (M.core_primary N₀ i ((hK i).symm ▸ M'.point_mem i))
  have hPrc:IsPreconnected (M.primary N₀ i):=isPreconnected_connectedComponentIn
  have hCl:closure (M.primary N₀ i)⊆U:=hPrc.closure.subset_connectedComponentIn hNewPoint (by simpa only [Nat.cast_mul] using hPre)
  let D:M'.level N₀:=⟨U,M'.primary_mem N₀ i⟩
  obtain ⟨hUo,hUb,hUf,hUc⟩:=M'.level_geometry hd N₀ D
  have hUne:U.Nonempty:=⟨M'.point i,M'.core_primary N₀ i (M'.point_mem i)⟩
  have hUs:=actual_full_target_simplyConnected hUo hUc hUb hUf hUne
  refine ⟨hCl,hUo,hUs,hUb,hCore,?_⟩
  have hImage:MapsTo F₀ U (M'.B i):=by have h:=M'.primary_pre N₀ i;rw [hN,add_zero] at h;exact h
  intro z hz
  constructor
  · have hOut:F₀ z∈O.U:=O.inside i (hImage hz.1)
    rw [hO,mem_setOf_eq,greenPotential_iterate d hd] at hOut
    rw [hO,mem_setOf_eq]
    have hD:1≤(d:ℝ)^N₀:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    exact (le_mul_of_one_le_left (greenPotential_nonneg d hd c z) hD).trans_lt hOut
  · intro hz'
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz'
    let l:=ZMod.finEquiv p j
    by_cases hli:l=i
    · exact hz.2 (hli ▸ hj)
    · have hjK:z∈M'.K l:=(hK l) ▸ hj
      have hFj:F₀ z∈M'.B l:=by
        have h:=M'.core_pre N₀ l hjK
        simpa only [Marked.pre,mem_preimage,hN,add_zero] using h
      exact disjoint_left.1 (M'.Bdisj hli) hFj (hImage hz.1)

end GeneralMultibrot.ActualPrimitiveEnlargedPrimary
end

/- Exact original draft ActualPrimitiveMeasuredWalkProvider.lean; SHA archive retained. -/
section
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
namespace GeneralMultibrot.ActualPrimitiveMeasuredWalkProvider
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

/-- Literal measured source leaf data, with exact physical class
walks and no arbitrary source count or measure assumption. -/
structure WalkData where
  Leaf:Type
  [mLeaf:MeasurableSpace Leaf]
  μ:Measure Leaf
  [finμ:IsFiniteMeasure μ]
  noatom:∀ℓ,μ {ℓ}=0
  start:Leaf→ZMod p
  g:Leaf→ℝ→ℂ
  W:∀ℓ:Leaf,PhysicalWalk (U:=Uₙ) (K:=(fun i:Fin q=>closure (e i).val))
    (e ⁻¹' range ((M.actualTower hd).prim n)) (g ℓ) (primaryIndex (τ:=τ) hd e start ℓ)
  mass:μ.real univ=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j
  smooth:∀ℓ,DifferentiableOn ℝ (g ℓ) (Ioo (0:ℝ) 1)
  smooth_deriv:∀ℓ,ContinuousOn (deriv (g ℓ)) (Ioo (0:ℝ) 1)
  flow:GeneralMultibrot.PrimitiveQuantitative.Flow μ (volume.restrict Uₙ) (ENNReal.ofReal (1:ℝ))
  pos:∀ℓ t,t∈Ioo (0:ℝ) 1→ g ℓ t∈Uₙ→ flow.pos (ℓ,t)=g ℓ t
  vel:∀ℓ t,t∈Ioo (0:ℝ) 1→ g ℓ t∈Uₙ→ flow.speed (ℓ,t)=‖deriv (g ℓ) t‖ₑ
attribute [instance] WalkData.mLeaf WalkData.finμ

variable (hc:c∈multibrotSet d)(hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U)
    (hK:∀i:ZMod p,M.K i=K (phase i))
    (hKconn:∀i,IsPreconnected (K i))(hKfull:∀i,IsPreconnected (K i)ᶜ)(hKnon:∀i,(K i).Nontrivial)
variable {y:ℕ}(Q:Fin y→ℝ→ℂ)(hQd:∀i t,DifferentiableAt ℝ (Q i) t)
    (hQsrc:∀Y:M.level (τ*p),frontier Y.val⊆⋃i,Q i '' Icc 0 1)
    (hQout:frontier (((criticalIter d c)^[τ*p]) ⁻¹' O.U)⊆⋃i,Q i '' Icc 0 1)

/-- Actual original enlarged primary disks for the one-hole
compression: every fine primary closure lies strictly inside its
own original enlarged disk, and the annulus is in the original
physical punctured plane. -/
structure PrimaryBuffer where
  B:ZMod p→Set ℂ
  openB:∀i,IsOpen (B i)
  simply:∀i,IsSimplyConnected (B i)
  bounded:∀i,IsBounded (B i)
  core:∀i,K (phase i)⊆B i
  fine:∀i,closure (M.primary n i)⊆B i
  annulus:∀i,B i\K (phase i)⊆physicalDomain O.U K
  sourceLow:∀i,∀z:physicalDomain Uₙ (fun i:Fin q=>closure (e i).val),
    z∈GeneralMultibrot.PrimitiveActualLowSystem.O Hₛ Lₛ
      (some (e.symm ((M.actualTower hd).prim n i)))→(z:ℂ)∈B i\K (phase i)

variable {M':Marked d p c}(O':Outer M')
variable (hOeq:O'.U=O.U)(hOldK:∀i,M.K i=M'.K i)
    (hOldB:∀i,closure (M.B i)⊆M'.B i)
variable (Cₛ:PhysicalHoles (((criticalIter d c)^[τ*p]) ⁻¹' O.U) (fun i:Fin q=>closure (e i).val))

include Cₛ Ex hO hK hOeq hOldK hOldB in
/-- The actual fine marked source low collars can all be chosen
strictly inside their own enlarged old primary annulus. This also
proves the literal source domain lies inside the original physical
punctured plane. -/
theorem actual_primary_buffer_provider:
    ∃Lₛ':LowSystem Hₛ,Nonempty (PrimaryBuffer O hd (K:=K) e Hₛ Lₛ')∧
      physicalDomain Uₙ (fun i:Fin q=>closure (e i).val)⊆physicalDomain O.U K:=by
  let B:ZMod p→Set ℂ:=fun i=>M'.primary n i
  have hP(i:ZMod p):closure (M.primary n i)⊆B i∧IsOpen (B i)∧IsSimplyConnected (B i)∧IsBounded (B i)∧
      K (phase i)⊆B i∧B i\K (phase i)⊆physicalDomain O.U K:=by
    have hh:=GeneralMultibrot.ActualPrimitiveEnlargedPrimary.actual_enlarged_primary (τ:=τ) O' hd (hOeq.trans hO) hOldK hOldB i
    have hKset:(fun j:Fin p=>M.K (ZMod.finEquiv p j))=K:=by
      funext j
      rw [hK,phase]
      exact congrArg K ((ZMod.finEquiv p).symm_apply_apply j)
    rw [hOeq,hKset,hK i] at hh
    exact hh
  have hXY:physicalDomain Uₙ (fun i:Fin q=>closure (e i).val)⊆physicalDomain O.U K:=by
    intro z hz
    constructor
    · have hG:F₀ z∈O.U:=hz.1
      rw [hO,mem_setOf_eq,greenPotential_iterate d hd] at hG
      rw [hO,mem_setOf_eq]
      have hD:1≤(d:ℝ)^n:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
      exact (le_mul_of_one_le_left (greenPotential_nonneg d hd c z) hD).trans_lt hG
    · intro hZ
      obtain ⟨j,hj⟩:=mem_iUnion.1 hZ
      let i:=ZMod.finEquiv p j
      have hi:phase i=j:=(ZMod.finEquiv p).symm_apply_apply j
      have hM:z∈M.K i:=by rw [hK,hi];exact hj
      let k:=e.symm ((M.actualTower hd).prim n i)
      have hIn:z∈closure (e k).val:=by dsimp [k];rw [e.apply_symm_apply];exact subset_closure (M.core_primary n i hM)
      exact hz.2 (mem_iUnion.2 ⟨k,hIn⟩)
  have hLow(i:ZMod p):∃ε>0,∀z∈S (hₛ (some (e.symm ((M.actualTower hd).prim n i)))),
      z.im<ε→Pₛ (some (e.symm ((M.actualTower hd).prim n i))) z∈B i:=by
    apply (Hₛ.af _).low (B i)
    apply (hP i).2.1.mem_nhdsSet.2
    change closure (e (e.symm ((M.actualTower hd).prim n i))).val⊆B i
    rw [e.apply_symm_apply]
    exact (hP i).1
  choose ε hε hL using hLow
  obtain ⟨s,hs,hS⟩:=actual_common_positive_height ε hε
  obtain ⟨L',hL'⟩:=actual_low_system_below Cₛ Hₛ Ex (fun _=>s) (fun _=>hs)
  refine ⟨L',⟨⟨B,fun i=>(hP i).2.1,fun i=>(hP i).2.2.1,fun i=>(hP i).2.2.2.1,
    fun i=>(hP i).2.2.2.2.1,fun i=>(hP i).1,fun i=>(hP i).2.2.2.2.2,?_⟩⟩,hXY⟩
  intro i z hz
  obtain ⟨v,hv,hEq⟩:=hz
  have hvS:=S_mono ((L'.half _).trans (half_le_self (Hₛ.pos _).le)) hv
  have hvE:=hv.2.trans ((hL' _).trans_le (hS i))
  exact ⟨hEq ▸ hL i v hvS hvE,fun h=> (hXY z.property).2 (mem_iUnion.2 ⟨phase i,h⟩)⟩

include L C Ex Lₛ hc hO hJ hClosed hSub hK hKconn hKfull hKnon hQd hQsrc hQout in
theorem actual_measured_walk_data
    (Pbuf:PrimaryBuffer O hd (K:=K) e Hₛ Lₛ)
    (hXY:physicalDomain Uₙ (fun i:Fin q=>closure (e i).val)⊆physicalDomain O.U K):Nonempty (WalkData O hd H D e):=by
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
  choose Ebad hEm hEn hFinite using hGood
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
  have hWalk(ℓ:S):Nonempty (PhysicalWalk (U:=Uₙ) (K:=(fun i:Fin q=>closure (e i).val))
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
    exact actual_canonical_retained_leaf H L C C.openDomain D A hA Hₛ Lₛ Ex
      (e ⁻¹' range ((M.actualTower hd).prim n)) ℓ.val.1 (hLeaf ℓ).2.1 (hm0 _ (hLeaf ℓ).1) (hm1 _ (hLeaf ℓ).1)
      hj₀ hj₁ heq (M.primary n i) (M.primary n k) (hPrim i) (hPrim k) (hCore i) (hCore k) hV hW
      (hContact (g ℓ) (hFinite ℓ.val.1 ℓ.val.2 (hLeaf ℓ).2.1 (hLeaf ℓ).2.2 (hLeaf ℓ).1))
      hXY (Pbuf.B i) (Pbuf.openB i) (Pbuf.simply i) (Pbuf.bounded i)
      (C.compact _) (hKconn _) (hKfull _) (hKnon _) (Pbuf.core i) (Pbuf.annulus i) hNo hIsle (Pbuf.sourceLow i)
  let W:∀ℓ:S,PhysicalWalk (U:=Uₙ) (K:=(fun i:Fin q=>closure (e i).val)) (e ⁻¹' range ((M.actualTower hd).prim n)) (g ℓ) (primaryIndex (τ:=τ) hd e start ℓ):=
    fun ℓ=>(hWalk ℓ).some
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
  refine ⟨{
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
    vel := ?_ }⟩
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
end GeneralMultibrot.ActualPrimitiveMeasuredWalkProvider
end
