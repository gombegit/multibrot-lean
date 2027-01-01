/- Recovery reconstruction: choose countable actual rational
escape windows on the original joint labelled transverse family.
The measured cut registry sees these SAME maximal partial lifts.
No measurable maximum-time or global endpoint lift postulate. -/
module
public import GeneralMultibrot.ActualALEscapeCleanLabels
public import GeneralMultibrot.ActualALMeasuredContactFamily
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALEscapeWindowRegistry GeneralMultibrot.ActualALMeasuredContactFamily
open GeneralMultibrot.ActualALCompactContactRegistry (boundarySet)
namespace GeneralMultibrot.ActualALIndexedEscapeWindows
set_option maxHeartbeats 3300000
variable {m n:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) f D)
variable (A:Arch ℂ (Option (Fin n)))(P:Finset (Fin n))
variable {S₀:Set (Fin m×ℝ)}(hS:MeasurableSet S₀)
local notation "P'"=>P.image some
variable (hDom:A.W=D)
variable (hMax:∀ℓ:S₀,∃τ:ℝ,0<τ∧τ≤1∧fiber (L ℓ.val.1) ℓ.val.2=Ioo 0 τ∧
  ∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] τ,leaf (L ℓ.val.1) ℓ.val.2 t∉C)
variable {C₀:Set ℂ}(hCc:IsCompact C₀)(hCD:C₀⊆D)(hOut:C₀ᶜ⊆A.intr none)
variable (hStart:∀ℓ:S₀,∃ε>0,∀t∈Ioo (0:ℝ) ε,∃i∈P,leaf (L ℓ.val.1) ℓ.val.2 t∈A.intr (some i))
variable (hFinite:∀ℓ:S₀,∀a b:ℝ,(∀t∈Icc a b,linePt ℓ.val.2 t∈(L ℓ.val.1).Good)→
  {t∈Icc a b|leaf (L ℓ.val.1) ℓ.val.2 t∈boundarySet A}.Finite)

include hS hDom hMax hCc hCD hOut hStart in
theorem actual_indexed_escape_windows:
    ∃u:ℕ→ℚ×ℚ,∃k:S₀→ℕ,Measurable k∧∀ℓ:S₀,
      let a:ℝ:=(u (k ℓ)).1
      let b:ℝ:=(u (k ℓ)).2
      a∈Ioo (0:ℝ) 1∧b∈Ioo (0:ℝ) 1∧a<b∧
      (∀t∈Icc a b,linePt ℓ.val.2 t∈(L ℓ.val.1).Good)∧
      (∃i∈P,leaf (L ℓ.val.1) ℓ.val.2 a∈A.intr (some i))∧
      leaf (L ℓ.val.1) ℓ.val.2 b∈A.intr none:=by
  obtain ⟨u,hu⟩:=exists_surjective_nat (ℚ×ℚ)
  let Test (ℓ:S₀)(k:ℕ):Prop:=test (L ℓ.val.1) A P' none ℓ.val.2 (u k).1 (u k).2
  have hTest(ℓ:S₀):∃k,Test ℓ k:=by
    obtain ⟨τ,hτ,hτ₁,hF,hEscape⟩:=hMax ℓ
    obtain ⟨a,b,hab⟩:=actual_window_exists (L ℓ.val.1) A P' none hτ hτ₁ hF hEscape
      hCc hCD hOut (by
        obtain ⟨ε,hε,hL⟩:=hStart ℓ
        refine ⟨ε,hε,fun t ht=>?_⟩
        obtain ⟨i,hi,he⟩:=hL t ht
        exact ⟨some i,Finset.mem_image.2 ⟨i,hi,rfl⟩,he⟩)
    obtain ⟨k,hk⟩:=hu (a,b)
    exact ⟨k,by simpa[Test,hk] using hab⟩
  have hM(k:ℕ):MeasurableSet {ℓ|Test ℓ k}:=by
    have hEq:{ℓ:S₀|Test ℓ k}=⋃i:Fin m,{ℓ|ℓ.val.1=i∧test (L i) A P' none ℓ.val.2 (u k).1 (u k).2}:=by
      ext ℓ
      simp only[mem_setOf_eq,mem_iUnion]
      exact ⟨fun h=>⟨ℓ.val.1,rfl,h⟩,by rintro ⟨i,hi,h⟩;subst i;exact h⟩
    rw[hEq]
    refine MeasurableSet.iUnion fun i=> ?_
    have hIndex : MeasurableSet {ℓ:S₀|ℓ.val.1=i} :=
      (measurableSet_singleton i).preimage (measurable_fst.comp measurable_subtypeVal)
    have hGood:MeasurableSet {x:ℝ|linePt x (u k).2∈(L i).Good}:=
      (L i).actual_partial_lift_open_holomorphic.1.measurableSet.preimage (by unfold linePt;fun_prop)
    have hEnd(t:ℝ):Measurable (fun x:ℝ=>leaf (L i) x t):=
      (L i).actual_endpoint_measurable.comp (by unfold linePt;fun_prop)
    have hTest':MeasurableSet {x:ℝ|test (L i) A P' none x (u k).1 (u k).2}:=by
      unfold test
      have hP:MeasurableSet {x:ℝ|∃j∈P',leaf (L i) x ((u k).1:ℝ)∈A.intr j}:=by
        rw[show {x:ℝ|∃j∈P',leaf (L i) x ((u k).1:ℝ)∈A.intr j}=⋃j∈P',{x|leaf (L i) x ((u k).1:ℝ)∈A.intr j} from by ext x;simp]
        exact Finset.measurableSet_biUnion _ fun j hj=>(A.io j).measurableSet.preimage (hEnd _)
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (hGood.inter (hP.inter ((A.io none).measurableSet.preimage (hEnd _)))))
    exact hIndex.inter (hTest'.preimage (measurable_snd.comp measurable_subtypeVal))
  let k:S₀→ℕ:=fun ℓ=>Nat.find (hTest ℓ)
  have hk:Measurable k:=by
    apply measurable_to_countable'
    intro n
    have he:k⁻¹'{n}={ℓ|Test ℓ n}\⋃r<n,{ℓ|Test ℓ r}:=by
      ext ℓ
      constructor
      · intro he
        have he':k ℓ=n:=he
        refine ⟨he' ▸ Nat.find_spec (hTest ℓ),?_⟩
        intro hn
        obtain ⟨r,hr,hP⟩:=mem_iUnion₂.1 hn
        have hN : Nat.find (hTest ℓ) = n := he'
        exact Nat.find_min (hTest ℓ) (by rw [hN]; exact hr) hP
      · intro hP
        have hle:k ℓ≤n:=Nat.find_min' (hTest ℓ) hP.1
        by_contra hn
        exact hP.2 (mem_iUnion₂.2 ⟨k ℓ,lt_of_le_of_ne hle hn,Nat.find_spec (hTest ℓ)⟩)
    rw[he]
    exact (hM n).diff (MeasurableSet.iUnion fun r=>MeasurableSet.iUnion fun _=>hM r)
  refine ⟨u,k,hk,fun ℓ=>?_⟩
  obtain ⟨ha,hab,hb,hPrim,hFin⟩:=Nat.find_spec (hTest ℓ)
  obtain ⟨τ,hτ,hτ₁,hF,hEscape⟩:=hMax ℓ
  have hbτ:((u (k ℓ)).2:ℝ)∈Ioo 0 τ:=hF ▸ hb
  refine ⟨⟨ha,hab.trans (hbτ.2.trans_le hτ₁)⟩,⟨hbτ.1,hbτ.2.trans_le hτ₁⟩,hab,?_,?_,hFin⟩
  · intro t ht
    change t∈fiber (L ℓ.val.1) ℓ.val.2
    rw[hF]
    exact ⟨ha.trans_le ht.1,ht.2.trans_lt hbτ.2⟩
  · obtain ⟨j,hj,he⟩:=hPrim
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.1 hj
    exact ⟨i,hi,he⟩

end GeneralMultibrot.ActualALIndexedEscapeWindows
