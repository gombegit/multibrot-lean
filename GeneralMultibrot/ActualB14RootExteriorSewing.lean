/- Sew one actual fixed exterior map to ALL finitely many root
bush interiors. The common exterior is the intersection of the
actual root complements. Distinct inner disks are disjoint, and
every overlap uses that root's literal conformal chart. The
uniform coefficient bound is max(K, β.K), not a sum over roots. -/
module
public import GeneralMultibrot.ActualB14SideRecursivePhysicalFilling
public import GeneralMultibrot.ActualB14PieceQcOpenCoverSewing
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 7500000

theorem actual_root_sew_uniform_many {ι:Type*}[Finite ι]
    (χ ψ:ι→ℂ≃ₜℂ){r Λ K:ℝ}(hr:1<r)(hΛ:r≤Λ)(hK:1≤K)
    (hSib:∀i j,i≠j→∀z,‖χ i z‖<r → r≤‖χ j z‖)
    (hSib':∀i j,i≠j→∀z,‖ψ i z‖<r → r≤‖ψ j z‖)
    (G:∀i,FilledPhysicalSideMap (χ i) (ψ i) r Λ K)(E:ℂ≃ₜℂ)
    {β:NoWanderingDomains.BeltramiCoeff}(hE:NoWanderingDomains.IsQCAnalytic E β)
    (hIn:∀i z,‖χ i z‖≤1→E z=(ψ i).symm (χ i z))
    (hInv:∀i z,‖ψ i z‖≤1→E.symm z=(χ i).symm (ψ i z)):
    ∃J:ℂ≃ₜℂ,∃γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic J γ∧γ.K≤max K β.K∧
      (∀i,EqOn J (G i).H {z:ℂ|‖χ i z‖<1})∧EqOn J E {z:ℂ|∀i,1/Λ<‖χ i z‖}∧
      (∀i z,1/Λ≤‖χ i z‖→‖χ i z‖≤1→J z=(ψ i).symm (χ i z)):=by
  classical
  have hΛ1:1<Λ:=hr.trans_le hΛ
  have hΛ0:0<Λ:=zero_lt_one.trans hΛ1
  have hcut:1/Λ<1:=by rw[div_lt_iff₀ hΛ0];simpa
  let V:Option ι→Set ℂ
    | none=>{z|∀i,1/Λ<‖χ i z‖}
    | some i=>{z|‖χ i z‖<1}
  let W:Option ι→Set ℂ
    | none=>{z|∀i,1/Λ<‖ψ i z‖}
    | some i=>{z|‖ψ i z‖<1}
  let f:Option ι→ℂ→ℂ
    | none=>E
    | some i=>(G i).H
  let g:Option ι→ℂ→ℂ
    | none=>E.symm
    | some i=>(G i).H.symm
  have hV:∀e,IsOpen (V e):=by
    intro e
    cases e with
    | none=>
      have h:V none=⋂i:ι,{z:ℂ|1/Λ<‖χ i z‖}:=by ext z;simp[V]
      rw[h]
      exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (χ i).continuous.norm)
    | some i=>exact isOpen_lt (χ i).continuous.norm continuous_const
  have hW:∀e,IsOpen (W e):=by
    intro e
    cases e with
    | none=>
      have h:W none=⋂i:ι,{z:ℂ|1/Λ<‖ψ i z‖}:=by ext z;simp[W]
      rw[h]
      exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (ψ i).continuous.norm)
    | some i=>exact isOpen_lt (ψ i).continuous.norm continuous_const
  have hCV:(⋃e,V e)=univ:=by
    ext z;simp only[mem_iUnion,mem_univ,iff_true]
    by_cases h:∃i,‖χ i z‖<1
    · obtain ⟨i,hi⟩:=h;exact ⟨some i,hi⟩
    · exact ⟨none,fun i=>hcut.trans_le (le_of_not_gt (fun hi=>h ⟨i,hi⟩))⟩
  have hCW:(⋃e,W e)=univ:=by
    ext z;simp only[mem_iUnion,mem_univ,iff_true]
    by_cases h:∃i,‖ψ i z‖<1
    · obtain ⟨i,hi⟩:=h;exact ⟨some i,hi⟩
    · exact ⟨none,fun i=>hcut.trans_le (le_of_not_gt (fun hi=>h ⟨i,hi⟩))⟩
  have hf:∀e,ContinuousOn (f e) (V e):=by
    intro e;cases e with
    | none=>exact E.continuous.continuousOn
    | some i=>exact (G i).H.continuous.continuousOn
  have hg:∀e,ContinuousOn (g e) (W e):=by
    intro e;cases e with
    | none=>exact E.symm.continuous.continuousOn
    | some i=>exact (G i).H.symm.continuous.continuousOn
  have hMi(i:ι):MapsTo (G i).H {z:ℂ|‖χ i z‖<1} {z:ℂ|‖ψ i z‖<1}:=by
    intro z hz
    change ‖ψ i ((G i).H z)‖<1
    by_contra! he
    have h:=(G i).invout ((G i).H z) (one_le_mul_of_one_le_of_one_le hΛ1.le he)
    rw[(G i).H.symm_apply_apply] at h
    have h':χ i z=ψ i ((G i).H z):=by simpa only [Homeomorph.apply_symm_apply] using congrArg (⇑(χ i)) h
    rw[←h'] at he;exact (not_lt_of_ge he) hz
  have hMii(i:ι):MapsTo (G i).H.symm {z:ℂ|‖ψ i z‖<1} {z:ℂ|‖χ i z‖<1}:=by
    intro z hz
    change ‖χ i ((G i).H.symm z)‖<1
    by_contra! he
    have h:=(G i).out ((G i).H.symm z) (one_le_mul_of_one_le_of_one_le hΛ1.le he)
    rw[(G i).H.apply_symm_apply] at h
    have h':ψ i z=χ i ((G i).H.symm z):=by simpa only [Homeomorph.apply_symm_apply] using congrArg (⇑(ψ i)) h
    rw[←h'] at he;exact (not_lt_of_ge he) hz
  have hMo:MapsTo E (V none) (W none):=by
    intro z hz i
    by_contra! he
    have h:=hInv i (E z) (he.trans hcut.le)
    rw[E.symm_apply_apply] at h
    have he':χ i z=ψ i (E z):=by simpa only [Homeomorph.apply_symm_apply] using congrArg (⇑(χ i)) h
    rw[←he'] at he;exact (not_le_of_gt (hz i)) he
  have hMoi:MapsTo E.symm (W none) (V none):=by
    intro z hz i
    by_contra! he
    have h:=hIn i (E.symm z) (he.trans hcut.le)
    rw[E.apply_symm_apply] at h
    have he':ψ i z=χ i (E.symm z):=by simpa only [Homeomorph.apply_symm_apply] using congrArg (⇑(ψ i)) h
    rw[←he'] at he;exact (not_le_of_gt (hz i)) he
  have hfm:∀e,MapsTo (f e) (V e) (W e):=by
    intro e;cases e with
    | none=>exact hMo
    | some i=>exact hMi i
  have hgm:∀e,MapsTo (g e) (W e) (V e):=by
    intro e;cases e with
    | none=>exact hMoi
    | some i=>exact hMii i
  have hfg:∀e z,z∈V e→ g e (f e z)=z:=by
    intro e z hz;cases e with
    | none=>exact E.symm_apply_apply z
    | some i=>exact (G i).H.symm_apply_apply z
  have hgf:∀e z,z∈W e→f e (g e z)=z:=by
    intro e z hz;cases e with
    | none=>exact E.apply_symm_apply z
    | some i=>exact (G i).H.apply_symm_apply z
  have hDis:∀i z,1/Λ<‖χ i z‖→1≤Λ*‖χ i z‖:=by
    intro i z hz
    have h:=mul_lt_mul_of_pos_left hz hΛ0
    rw[mul_one_div_cancel hΛ0.ne'] at h
    exact h.le
  have hDis':∀i z,1/Λ<‖ψ i z‖→1≤Λ*‖ψ i z‖:=by
    intro i z hz
    have h:=mul_lt_mul_of_pos_left hz hΛ0
    rw[mul_one_div_cancel hΛ0.ne'] at h
    exact h.le
  have hfa:∀e e',EqOn (f e) (f e') (V e∩V e'):=by
    intro e e' z hz
    cases e with
    | none=>
      cases e' with
      | none=>rfl
      | some i=>exact (hIn i z hz.2.le).trans ((G i).out z (hDis i z (hz.1 i))).symm
    | some i=>
      cases e' with
      | none=>exact ((G i).out z (hDis i z (hz.2 i))).trans (hIn i z hz.1.le).symm
      | some j=>
        by_cases h:i=j
        · subst j;rfl
        · exact False.elim ((hz.2.trans hr).not_ge (hSib i j h z (hz.1.trans hr)))
  have hga:∀e e',EqOn (g e) (g e') (W e∩W e'):=by
    intro e e' z hz
    cases e with
    | none=>
      cases e' with
      | none=>rfl
      | some i=>exact (hInv i z hz.2.le).trans ((G i).invout z (hDis' i z (hz.1 i))).symm
    | some i=>
      cases e' with
      | none=>exact ((G i).invout z (hDis' i z (hz.2 i))).trans (hInv i z hz.1.le).symm
      | some j=>
        by_cases h:i=j
        · subst j;rfl
        · exact False.elim ((hz.2.trans hr).not_ge (hSib' i j h z (hz.1.trans hr)))
  have hQC:∀e z,z∈V e→BoundedLocalQC (f e) z (max K β.K):=by
    intro e z hz
    cases e with
    | none=>exact ⟨E,β,hE,le_max_right _ _,Filter.Eventually.of_forall fun _=>rfl⟩
    | some i=>exact ((G i).qc z (hz.trans hr)).mono (le_max_left _ _)
  obtain ⟨J,γ,hJ,hJk,hJf,_⟩:=actual_open_cover_QC_sewing V W hV hW hCV hCW f g hf hg hfm hgm hfg hgf hfa hga
    (hK.trans (le_max_left _ _)) hQC
  refine ⟨J,γ,hJ,hJk,fun i=>hJf (some i),hJf none,?_⟩
  intro i z hz hz'
  by_cases he:‖χ i z‖<1
  · rw[hJf (some i) he]
    have h:=mul_le_mul_of_nonneg_left hz hΛ0.le
    rw[mul_one_div_cancel hΛ0.ne'] at h
    exact (G i).out z h
  · have hOther:∀j,1/Λ<‖χ j z‖:=by
      intro j
      by_cases hh:j=i
      · subst j;exact hcut.trans_le (le_of_not_gt he)
      · exact ((hcut.trans hr).trans_le (hSib i j (Ne.symm hh) z (hz'.trans_lt hr)))
    rw[hJf none hOther]
    exact hIn i z hz'

end GeneralMultibrot.ActualB14PieceQc
