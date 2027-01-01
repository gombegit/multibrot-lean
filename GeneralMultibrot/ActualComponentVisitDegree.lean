/- Degree upper bound by actual postcritical visit count in the
target of a physical preimage component. Includes critical fibers. -/
module
public import GeneralMultibrot.ActualProperIterateCriticalCountCore
public import GeneralMultibrot.ActualKLFiberTelescope
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory Bornology
open scoped Classical BigOperators
open GeneralMultibrot
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.PrimitiveActualOneStepSheets GeneralMultibrot.PrimitivePhysicalTowerDegree
open GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.ActualKLFiberTelescope
namespace GeneralMultibrot.ActualComponentVisitDegree
set_option maxHeartbeats 4000000

noncomputable def visitCount (d:ℕ)(c:ℂ)(V:Set ℂ):ℕ→ℕ
  | 0=>0
  | n+1=>visitCount d c V n+(if (criticalIter d c)^[n+1] 0∈V then 1 else 0)

theorem actual_component_degree_visit_bound {d:ℕ}(hd:2≤d)(c:ℂ){V:Set ℂ}
    (hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:IsBounded V)(hVf:IsPreconnected Vᶜ):
    ∀(n:ℕ){a:ℂ},(criticalIter d c)^[n] a∈V→
    let U:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a
    ∀w∈V,Nat.card {z:ℂ//z∈U∧(criticalIter d c)^[n] z=w}≤d^(visitCount d c V n):=by
  classical
  let f:=criticalIter d c
  intro n
  induction n with
  | zero=>
    intro a ha U w hw
    let e:{z:ℂ//z∈U∧f^[0] z=w}↪Unit:=
      ⟨fun _=>(),fun x y _=>Subtype.ext (x.2.2.trans y.2.2.symm)⟩
    simpa [visitCount] using Nat.card_le_card_of_injective e e.injective
  | succ n ih=>
    intro a ha U w hw
    let W:=connectedComponentIn (f^[n]⁻¹' V) (f a)
    have haW:f^[n] (f a)∈V:=by rwa [←iterate_succ_apply]
    have hW:f '' U=W:=by
      have H:=phase_image_component hd c (n:=n+1) (i:=1) (by omega) hVo hVb ha
      simpa [U,W,f] using H
    have hU:U=connectedComponentIn (f⁻¹' W) a:=by
      have hUsub:U⊆f⁻¹' W:=fun z hz=>hW ▸ mem_image_of_mem f hz
      have haU:a∈U:=mem_connectedComponentIn ha
      have hA:a∈f⁻¹' W:=hUsub haU
      refine ((isPreconnected_connectedComponentIn : IsPreconnected U).subset_connectedComponentIn haU hUsub).antisymm ?_
      apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hA)
      intro z hz
      have hz':f z∈W:=(connectedComponentIn_subset (f⁻¹' W) a) hz
      have hF:f^[n] (f z)∈V:=(connectedComponentIn_subset (f^[n]⁻¹' V) (f a)) hz'
      rwa [←iterate_succ_apply] at hF
    have hWo:IsOpen W:=(hVo.preimage (LittleCycleDynamics.iterate_holo d c n).continuous).connectedComponentIn
    have hWb:IsBounded W:=(iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _)
    have hWf:IsPreconnected Wᶜ:=actual_return_source_full hd hVo hVb hVf
    let j:ℕ:=if f^[n+1] 0∈V then 1 else 0
    let A:={z:ℂ//z∈U∧f^[n+1] z=w}
    let B:={b:ℂ//b∈W∧f^[n] b=w}
    let C:=fun b:B=>{z:ℂ//z∈U∧f z=b.val}
    have hParent:Nat.card B≤d^(visitCount d c V n):=ih haW w hw
    letI:Finite B:=((actual_iterate_finite_fiber hd c n w).subset
      (show {z:ℂ|z∈W∧f^[n] z=w}⊆{z:ℂ|f^[n] z=w} from fun _ hz=>hz.2)).to_subtype
    letI:Fintype B:=Fintype.ofFinite _
    letI (b:B):Finite (C b):=((actual_iterate_finite_fiber hd c 1 b.val).subset
      (show {z:ℂ|z∈U∧f z=b.val}⊆{z:ℂ|f^[1] z=b.val} from fun _ hz=>by simpa using hz.2)).to_subtype
    have hStep(b:B):Nat.card (C b)≤d^j:=by
      by_cases hb:b.val=c
      · have hZero(z:C b):z.val=0:=by
          have he:z.val^d=0:=by
            have hz:f z.val=c:=z.2.2.trans hb
            change z.val^d+c=c at hz
            exact add_right_cancel (hz.trans (zero_add c).symm)
          by_contra hz
          exact (pow_ne_zero d hz) he
        let e:C b↪Unit:=⟨fun _=>(),fun x y _=>Subtype.ext ((hZero x).trans (hZero y).symm)⟩
        exact (by simpa using Nat.card_le_card_of_injective e e.injective :
          Nat.card (C b)≤1).trans (one_le_pow₀ (by omega) )
      · have hA:f a∈W:=mem_connectedComponentIn haW
        have H:=actual_preimage_component_local_card hd c hWo isPreconnected_connectedComponentIn hWb hWf hA b.2.1 hb
        rw [←hU] at H
        change Nat.card (C b)=_ at H
        rw [H]
        by_cases h0:(0:ℂ)∈U
        · have hvisit:f^[n+1] 0∈V:=(connectedComponentIn_subset (f^[n+1]⁻¹' V) a) h0
          rw [if_pos h0,show j=1 from if_pos hvisit,pow_one]
        · simp [h0]
          exact one_le_pow₀ (by omega)
    let e:A≃Σb:B,C b:=
      {toFun:=fun z=>⟨⟨f z,hW ▸ mem_image_of_mem f z.2.1,by
        have H:=z.2.2; rwa [iterate_succ_apply] at H⟩,⟨z,z.2.1,rfl⟩⟩
       invFun:=fun b=>⟨b.2,b.2.2.1,by rw [iterate_succ_apply,b.2.2.2];exact b.1.2.2⟩
       left_inv:=fun z=>Subtype.ext rfl
       right_inv:=by rintro ⟨⟨v,hv,hv'⟩,⟨z,hz,he⟩⟩;change f z=v at he;subst v;rfl}
    calc
      Nat.card A=Nat.card (Σb:B,C b):=Nat.card_congr e
      _=∑b:B,Nat.card (C b):=Nat.card_sigma
      _≤∑_b:B,d^j:=Finset.sum_le_sum fun b _=>hStep b
      _=Nat.card B*d^j:=by
        rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,nsmul_eq_mul]
        simp
      _≤d^(visitCount d c V n)*d^j:=Nat.mul_le_mul_right _ hParent
      _=d^(visitCount d c V (n+1)):=by rw [visitCount,pow_add]

end GeneralMultibrot.ActualComponentVisitDegree
