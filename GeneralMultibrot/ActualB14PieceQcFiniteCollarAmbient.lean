/-  Finite disjoint ambient collar bumps. Their number is the fixed
number of boundary circles of ONE normalized piece, not the tower
depth. Bilipschitz and actual QC bounds are uniform in the index. -/
module
public import GeneralMultibrot.ActualB14PieceQcBilipschitzCollarCorrection
public import GeneralMultibrot.ActualB14PieceQcLocalGermComposition
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSPolynomialQCLift
open GeneralMultibrot.ActualAKLSQCLocalDistortion
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3200000

theorem actual_bilipschitz_QC_disjoint_finite_patches {ι:Type*}[DecidableEq ι]
    (S:ι→Set ℂ)(hDis:∀i j,i≠j→Disjoint (S i) (S j))
    (m φ:ι→ℂ→ℂ)(K:Set ℂ)(hK:∀i,MapsTo (m i) K (S i))
    (H:ι→ℂ≃ₜℂ)(β:ι→NoWanderingDomains.BeltramiCoeff)
    (hQC:∀i,NoWanderingDomains.IsQCAnalytic (H i) (β i))(hQ:∀i,(β i).K≤2)
    (hFix:∀i,∀z∉S i,H i z=z)(hCap:∀i w,w∈K→H i (m i w)=φ i w)
    (hLip:∀i x y,dist x y/2≤dist (H i x) (H i y)∧dist (H i x) (H i y)≤2*dist x y)
    (I:Finset ι):∃F:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F b∧b.K≤(2:ℝ)^I.card∧
      (∀i∈I,∀w∈K,F (m i w)=φ i w)∧
      (∀z,(∀i∈I,z∉S i)→F z=z)∧
      ∀x y,dist x y/(2:ℝ)^I.card≤dist (F x) (F y)∧dist (F x) (F y)≤(2:ℝ)^I.card*dist x y:=by
  have hMS:∀i,MapsTo (H i) (S i) (S i):=by
    intro i z hz
    by_contra h
    have he:H i (H i z)=H i z:=hFix i _ h
    have he':H i z=z:=(H i).injective he
    exact h (he'.symm ▸ hz)
  have hφ:∀i,MapsTo (φ i) K (S i):=fun i w hw=>(hCap i w hw) ▸hMS i (hK i hw)
  induction I using Finset.induction_on with
  | empty=>
    obtain ⟨b,hb,hbK⟩:=actual_affine_QC_one (a:=1) one_ne_zero (0:ℂ)
    refine ⟨Homeomorph.refl ℂ,b,?_,by simpa using hbK,by simp,by simp,by simp⟩
    change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) b
    simpa only[one_mul,add_zero] using hb
  | @insert i J hi ih=>
    obtain ⟨F,b,hF,hFK,hFC,hFF,hFL⟩:=ih
    let G:=F.trans (H i)
    obtain ⟨c,hG,hGK⟩:=actual_qc_comp_bound (hQC i) hF
    refine ⟨G,c,hG,hGK.trans ?_,?_,?_,?_⟩
    · rw[Finset.card_insert_of_notMem hi,pow_succ]
      calc (β i).K*b.K≤2*(2:ℝ)^J.card:=mul_le_mul (hQ i) hFK (by linarith[b.one_le_K]) (by norm_num)
        _=(2:ℝ)^J.card*2:=by ring
    · intro j hj w hw
      rcases Finset.mem_insert.1 hj with hij | hj
      · subst j
        have hFid:F (m i w)=m i w:=hFF _ (fun l hl=>disjoint_left.1 (hDis i l (by intro he;subst l;exact hi hl)) (hK i hw))
        change H i (F (m i w))=φ i w
        rw[hFid,hCap i w hw]
      · have hFj:=hFC j hj w hw
        change H i (F (m j w))=φ j w
        rw[hFj,hFix i _ (disjoint_left.1 (hDis j i (by intro he;subst j;exact hi hj)) (hφ j hw))]
    · intro z hz
      change H i (F z)=z
      rw[hFF z (fun j hj=>hz j (Finset.mem_insert_of_mem hj)),hFix i z (hz i (Finset.mem_insert_self _ _))]
    · intro x y
      change dist x y/(2:ℝ)^(insert i J).card≤dist (H i (F x)) (H i (F y))∧_
      rw[Finset.card_insert_of_notMem hi,pow_succ]
      have h1:=hFL x y
      have h2:=hLip i (F x) (F y)
      constructor
      · rw[←div_div]
        exact (div_le_div_of_nonneg_right h1.1 (by norm_num)).trans h2.1
      · calc _≤2*dist (F x) (F y):=h2.2
          _≤2*((2:ℝ)^J.card*dist x y):=mul_le_mul_of_nonneg_left h1.2 (by norm_num)
          _=_:=by ring

/-- The same chosen homeomorphism also has a uniformly controlled
inverse, with the same local QC constant and bilipschitz factor. -/
theorem actual_QC_bilipschitz_inverse {F:ℂ≃ₜℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hF:NoWanderingDomains.IsQCAnalytic F b){K:ℝ}(hK:0<K)(hb:b.K≤K)
    (hLip:∀x y,dist x y/K≤dist (F x) (F y)∧dist (F x) (F y)≤K*dist x y):
    ∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic F.symm β∧β.K≤K∧
      ∀x y,dist x y/K≤dist (F.symm x) (F.symm y)∧dist (F.symm x) (F.symm y)≤K*dist x y:=by
  obtain ⟨β,hβ,hβK⟩:=actual_qc_inversion_K hF
  have he:hF.1.1.homeomorph (⇑F)=F:=by ext x;exact IsHomeomorph.homeomorph_apply _ _ _
  rw[he] at hβ
  refine ⟨β,hβ,hβK.trans hb,?_⟩
  intro x y
  have h:=hLip (F.symm x) (F.symm y)
  rw[F.apply_symm_apply,F.apply_symm_apply] at h
  exact ⟨(div_le_iff₀ hK).2 (by simpa only[mul_comm] using h.2),
    by simpa only[mul_comm] using (div_le_iff₀ hK).1 h.1⟩

end GeneralMultibrot.ActualB14PieceQc
