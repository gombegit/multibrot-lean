/- Retain the full genuine fixed-end square of the ordered bridge
realization, in the enlarged literal old source exterior (the raw
endpoints are on positive contours, rather than original cores).
No arbitrary endpoint-moving compact homotopy is used. -/
module
public import GeneralMultibrot.ActualPrimitiveBlockRealizationCore
public import GeneralMultibrot.ActualPrimitivePhysicalConcDetour
@[expose] public section
noncomputable section
open Set Function Topology unitInterval
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveBlockRealization
namespace GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
set_option maxHeartbeats 3500000
variable {X:Type*}[TopologicalSpace X][T2Space X]
def Fixed (V:Set X)(a b:C(I,X)):Prop:=
  ∃H:C(I×I,X),(∀t,H (0,t)=a t)∧(∀t,H (1,t)=b t)∧
    (∀s,H (s,0)=a 0)∧(∀s,H (s,1)=a 1)∧∀z,H z∈V

theorem fixed_iff {V:Set X}{a b:C(I,X)}:
    Fixed V a b↔ContinuousMap.HomotopicWith a b
      (fun f=>f 0=a 0∧f 1=a 1∧∀t,f t∈V):=by
  constructor
  · rintro ⟨H,h0,h1,hL,hR,hV⟩
    exact ⟨⟨⟨H,h0,h1⟩,fun s=>⟨hL s,hR s,fun t=>hV (s,t)⟩⟩⟩
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap,H.map_zero_left,H.map_one_left,
      fun s=>(H.prop' s).1,fun s=>(H.prop' s).2.1,fun z=>(H.prop' z.1).2.2 z.2⟩

theorem Fixed.trans {V:Set X}{a b c:C(I,X)}(h:Fixed V a b)(k:Fixed V b c):Fixed V a c:=by
  have he:=fixed_iff.mp h
  have hk:=fixed_iff.mp k
  have hL:b 0=a 0:=by obtain ⟨H,h0,h1,hL,hR,hV⟩:=h;exact (h1 0).symm.trans (hL 1)
  have hR:b 1=a 1:=by obtain ⟨H,h0,h1,hL,hR,hV⟩:=h;exact (h1 1).symm.trans (hR 1)
  rw [hL,hR] at hk
  exact fixed_iff.mpr (ContinuousMap.HomotopicWith.trans he hk)

theorem actual_fixed_reparam {V:Set X}(a:C(I,X))(ha:∀t,a t∈V)
    (f:C(I,I))(h0:f 0=0)(h1:f 1=1):Fixed V a (a.comp f):=by
  let P(z:I×I):I:=⟨(1-(z.1:ℝ))*(z.2:ℝ)+(z.1:ℝ)*(f z.2:ℝ),by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.property.2) z.2.property.1) (mul_nonneg z.1.property.1 (f z.2).property.1)
    · have hA:=mul_le_of_le_one_right (sub_nonneg.mpr z.1.property.2) z.2.property.2
      have hB:=mul_le_of_le_one_right z.1.property.1 (f z.2).property.2
      linarith⟩
  have hPc:Continuous P:=by unfold P;apply Continuous.subtype_mk;fun_prop
  refine ⟨⟨fun z=>a (P z),a.continuous.comp hPc⟩,?_,?_,?_,?_,fun _=>ha _⟩
  · intro t;change a (P (0,t))=a t;rw [show P (0,t)=t from Subtype.ext (by simp [P])]
  · intro t;change a (P (1,t))=a (f t);rw [show P (1,t)=f t from Subtype.ext (by simp [P])]
  · intro s;change a (P (s,0))=a 0;rw [show P (s,0)=0 from Subtype.ext (by simp [P,h0])]
  · intro s;change a (P (s,1))=a 1;rw [show P (s,1)=1 from Subtype.ext (by simp [P,h1])]

theorem actual_bridge_fixed_ends {γ:C(I,X)}{F₀ F₁ J V:Set X}{L:List C(I,X)}
    (h:BridgeCuts γ F₀ F₁ J 0 1 L)(hPr:Proper F₀ γ)
    (hSub:F₀ᶜ⊆V)(h0:γ 0∈V)(h1:γ 1∈V):
    ∃b:C(I,X),Conc J L b∧Fixed V γ b:=by
  have hOld:∀u∈Ioo (0:I) 1,γ u∉F₀:=fun u hu=>hPr.2.2 u (ne_of_gt hu.1) (ne_of_lt hu.2)
  obtain ⟨f,hf0,hf1,_,hf,K,hK0,hKe,hKi,hC⟩:=actual_bridge_interval h hOld
  have hγ:∀t,γ t∈V:=by
    intro t
    by_cases ht:t=0
    · simpa [ht] using h0
    by_cases ht':t=1
    · simpa [ht'] using h1
    exact hSub (hPr.2.2 _ ht ht')
  have he:Fixed V γ (γ.comp f):=actual_fixed_reparam γ hγ f hf0 hf1
  have hh:Fixed V (γ.comp f) (K.curry 1):=by
    refine ⟨K,fun t=>congrFun (congrArg DFunLike.coe hK0) t,fun _=>rfl,?_,?_,?_⟩
    · intro s;change K (s,0)=γ (f 0);rw [hf0];exact (hKe s).1
    · intro s;change K (s,1)=γ (f 1);rw [hf1];exact (hKe s).2
    · intro z
      by_cases ht:z.2=0
      · rw [show z=(z.1,0) from Prod.ext rfl ht,(hKe z.1).1];exact h0
      by_cases ht':z.2=1
      · rw [show z=(z.1,1) from Prod.ext rfl ht',(hKe z.1).2];exact h1
      exact hSub (hKi z.1 z.2 ht ht')
  exact ⟨K.curry 1,hC,he.trans hh⟩
end GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
#print axioms GeneralMultibrot.ActualPrimitiveBridgeFixedEnds.actual_bridge_fixed_ends
