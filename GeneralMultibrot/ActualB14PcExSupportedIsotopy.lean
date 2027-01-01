/- Actual supported physical isotopies for PcEx, including
the exterior neighborhood of infinity. Each slice has its
actual inverse and the inverse family is jointly continuous. -/
module
public import GeneralMultibrot.ActualB14PcExMarkedAlexander
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualAKLSInversionLocalQC
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
local notation "J₁"=>Set.prod I₁ (univ:Set ℂ)
set_option maxHeartbeats 4500000

structure PcExIsotopy (F:ℂ≃ₜℂ)(U:Set ℂ) where
  P:ℝ × ℂ→ℂ
  Q:ℝ × ℂ→ℂ
  contP:ContinuousOn P J₁
  contQ:ContinuousOn Q J₁
  left:∀t∈I₁,∀z,Q (t,P (t,z))=z
  right:∀t∈I₁,∀z,P (t,Q (t,z))=z
  start:∀z,P (0,z)=z
  finish:∀z,P (1,z)=F z
  out:∀t∈I₁,∀z∉U,P (t,z)=z

def PcExIsotopy.inj {F:ℂ≃ₜℂ}{U:Set ℂ}(P:PcExIsotopy F U)(t:ℝ)(ht:t∈I₁):
    Injective (fun z:ℂ=>P.P (t,z)):=fun x y h=>by
  exact (P.left t ht x).symm.trans ((congrArg (fun z=>P.Q (t,z)) h).trans (P.left t ht y))

/-- Physical inner correction, fixing its own actual center. -/
theorem actual_PcEx_inner_isotopy (A F:ℂ≃ₜℂ){r:ℝ}(hr:0<r)
    (hOut:∀z:ℂ,r≤‖A z‖→F z=z)(hFix:F (A.symm 0)=A.symm 0):
    ∃P:PcExIsotopy F {z|‖A z‖<r},∀t∈I₁,P.P (t,A.symm 0)=A.symm 0:=by
  let D:=A.symm.trans (F.trans A)
  have hD0:D 0=0:=by change A (F (A.symm 0))=0;rw[hFix,A.apply_symm_apply]
  have hD(z:ℂ)(hz:r≤‖z‖):D z=z:=by
    change A (F (A.symm z))=z
    rw[hOut _ (by rw[A.apply_symm_apply];exact hz),A.apply_symm_apply]
  obtain ⟨hP,hQ,_,hL,hR,h0,h1,hFix0,hFixed⟩:=actual_pcExAlexander_full D hr hD0 hD
  let P:ℝ × ℂ→ℂ:=fun p=>A.symm (pcExAlexander D (p.1,A p.2))
  let Q:ℝ × ℂ→ℂ:=fun p=>A.symm (pcExAlexander D.symm (p.1,A p.2))
  have hPc:ContinuousOn P J₁:=A.symm.continuous.continuousOn.comp
    (hP.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
      (fun z hz=>⟨hz.1,mem_univ _⟩)) (mapsTo_univ _ _)
  have hQc:ContinuousOn Q J₁:=A.symm.continuous.continuousOn.comp
    (hQ.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
      (fun z hz=>⟨hz.1,mem_univ _⟩)) (mapsTo_univ _ _)
  refine ⟨⟨P,Q,hPc,hQc,?_,?_,?_,?_,?_⟩,?_⟩
  · intro t ht z
    dsimp[P,Q]
    rw[A.apply_symm_apply,hL,A.symm_apply_apply]
  · intro t ht z
    dsimp[P,Q]
    rw[A.apply_symm_apply,hR,A.symm_apply_apply]
  · intro z;dsimp[P];rw[h0,A.symm_apply_apply]
  · intro z;dsimp[P];rw[h1];simp[D]
  · intro t ht z hz
    dsimp[P]
    rw[hFixed t ht _ (le_of_not_gt hz),A.symm_apply_apply]
  · intro t ht
    dsimp[P]
    rw[A.apply_symm_apply,hFix0]

theorem continuous_invConj_homeomorph (D:ℂ≃ₜℂ)(h0:D 0=0):Continuous (invConj D):=by
  rw[continuous_iff_continuousAt]
  intro z
  by_cases hz:z=0
  · subst z
    have he:invConj D 0=0:=by simp[invConj,h0]
    rw[continuousAt_iff_punctured_nhds,he]
    exact tendsto_inv₀_cobounded.comp ((tendsto_homeomorph_cobounded D).comp (tendsto_inv₀_nhdsNE_zero (α:=ℂ)))
  · exact (D.continuous.continuousAt.comp (continuousAt_inv₀ hz)).inv₀
      (fun he=>inv_ne_zero hz (D.injective (he.trans h0.symm)))

def pcExInvHomeo (D:ℂ≃ₜℂ)(h0:D 0=0):ℂ≃ₜℂ where
  toFun:=invConj D
  invFun:=invConj D.symm
  left_inv:=by intro z;simp[invConj]
  right_inv:=by intro z;simp[invConj]
  continuous_toFun:=continuous_invConj_homeomorph D h0
  continuous_invFun:=continuous_invConj_homeomorph D.symm ((congrArg D.symm h0).symm.trans (D.symm_apply_apply 0))

private theorem pcEx_inverted_Alexander_contains_ball (E:ℂ≃ₜℂ){r:ℝ}(hr:0<r)
    (h0:E 0=0)(hOut:∀z:ℂ,r≤‖z‖→E z=z):
    ∀p:ℝ × ℂ,p.1∈I₁→‖p.2‖≤1/r→(pcExAlexander E (p.1,p.2⁻¹))⁻¹=p.2:=by
  rintro ⟨t,z⟩ ht hz
  by_cases he:z=0
  · subst z;rw[inv_zero,actual_pcExAlexander_fix_zero E h0,inv_zero]
  · have hR:r≤‖z⁻¹‖:=by
      rw[norm_inv];exact (le_inv_comm₀ (norm_pos_iff.2 he) hr).1 (by simpa[one_div] using hz)
    rw[actual_pcExAlexander_fix E hr hOut t ht _ hR,inv_inv]

private theorem pcEx_inverted_Alexander_continuous (E:ℂ≃ₜℂ){r:ℝ}(hr:0<r)
    (h0:E 0=0)(hOut:∀z:ℂ,r≤‖z‖→E z=z):
    ContinuousOn (fun p:ℝ × ℂ=>(pcExAlexander E (p.1,p.2⁻¹))⁻¹) J₁:=by
  let P:ℝ × ℂ→ℂ:=fun p=>(pcExAlexander E (p.1,p.2⁻¹))⁻¹
  let C:=I₁×ˢ{z:ℂ|‖z‖≤1/r}
  let L:=I₁×ˢ{z:ℂ|1/r≤‖z‖}
  have hC:IsClosed C:=isClosed_Icc.prod (isClosed_le continuous_norm continuous_const)
  have hL:IsClosed L:=isClosed_Icc.prod (isClosed_le continuous_const continuous_norm)
  have hPc:ContinuousOn P C:=continuous_snd.continuousOn.congr (fun p hp=>
    pcEx_inverted_Alexander_contains_ball E hr h0 hOut p hp.1 hp.2)
  have hLc:ContinuousOn (fun p:ℝ × ℂ=>(p.1,p.2⁻¹)) L:=
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.inv₀ (fun p hp=>
      norm_pos_iff.1 ((one_div_pos.2 hr).trans_le hp.2)))
  have hP':ContinuousOn (fun p:ℝ × ℂ=>pcExAlexander E (p.1,p.2⁻¹)) L:=
    (actual_pcExAlexander_continuous E hr hOut).comp hLc (fun p hp=>⟨hp.1,mem_univ _⟩)
  have hPl:ContinuousOn P L:=hP'.inv₀ (fun p hp h=>by
    have hh:=actual_pcExAlexander_inverse E p.1 p.2⁻¹
    rw[h,actual_pcExAlexander_fix_zero E.symm ((congrArg E.symm h0).symm.trans (E.symm_apply_apply 0))] at hh
    exact inv_ne_zero (norm_pos_iff.1 ((one_div_pos.2 hr).trans_le hp.2)) hh.symm)
  exact (hPc.union_of_isClosed hPl hC hL).mono (fun p hp=>by
    rcases le_total ‖p.2‖ (1/r) with h|h
    · exact Or.inl ⟨hp.1,h⟩
    · exact Or.inr ⟨hp.1,h⟩)

/-- Physical exterior supported isotopy, fixing the entire
parent closed inner support complement. -/
theorem actual_PcEx_outer_isotopy (A F:ℂ≃ₜℂ){r:ℝ}(hr:0<r)
    (hOut:∀z:ℂ,‖A z‖≤1/r→F z=z):
    Nonempty (PcExIsotopy F {z|1/r<‖A z‖}):=by
  let D:=A.symm.trans (F.trans A)
  have hD(z:ℂ)(hz:‖z‖≤1/r):D z=z:=by
    change A (F (A.symm z))=z
    rw[hOut _ (by rw[A.apply_symm_apply];exact hz),A.apply_symm_apply]
  have hD0:D 0=0:=hD 0 (by simpa using (one_div_pos.2 hr).le)
  let E:=pcExInvHomeo D hD0
  have hE0:E 0=0:=by change (D (0:ℂ)⁻¹)⁻¹=0;simp[hD0]
  have hEi0:E.symm 0=0:=(congrArg E.symm hE0).symm.trans (E.symm_apply_apply 0)
  have hE(z:ℂ)(hz:r≤‖z‖):E z=z:=by
    have hz0:z≠0:=norm_pos_iff.1 (hr.trans_le hz)
    have hzI:‖z⁻¹‖≤1/r:=by
      rw[norm_inv];simpa only[one_div] using (inv_le_inv₀ (norm_pos_iff.2 hz0) hr).2 hz
    change (D z⁻¹)⁻¹=z
    rw[hD _ hzI,inv_inv]
  have hEi(z:ℂ)(hz:r≤‖z‖):E.symm z=z:=by
    apply E.injective;rw[E.apply_symm_apply,hE z hz]
  let P:ℝ × ℂ→ℂ:=fun p=>A.symm ((pcExAlexander E (p.1,(A p.2)⁻¹))⁻¹)
  let Q:ℝ × ℂ→ℂ:=fun p=>A.symm ((pcExAlexander E.symm (p.1,(A p.2)⁻¹))⁻¹)
  have hPc:ContinuousOn P J₁:=A.symm.continuous.continuousOn.comp
    ((pcEx_inverted_Alexander_continuous E hr hE0 hE).comp
      (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn (fun p hp=>⟨hp.1,mem_univ _⟩))
    (mapsTo_univ _ _)
  have hQc:ContinuousOn Q J₁:=A.symm.continuous.continuousOn.comp
    ((pcEx_inverted_Alexander_continuous E.symm hr hEi0 hEi).comp
      (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn (fun p hp=>⟨hp.1,mem_univ _⟩))
    (mapsTo_univ _ _)
  refine ⟨⟨P,Q,hPc,hQc,?_,?_,?_,?_,?_⟩⟩
  · intro t ht z
    dsimp[P,Q];rw[A.apply_symm_apply,inv_inv,actual_pcExAlexander_inverse E,inv_inv,A.symm_apply_apply]
  · intro t ht z
    dsimp[P,Q];rw[A.apply_symm_apply,inv_inv,show pcExAlexander E (t,pcExAlexander E.symm (t,(A z)⁻¹))=(A z)⁻¹ by simpa only[Homeomorph.symm_symm] using actual_pcExAlexander_inverse E.symm t ((A z)⁻¹),inv_inv,A.symm_apply_apply]
  · intro z;dsimp[P];simp[pcExAlexander]
  · intro z;dsimp[P];simp[pcExAlexander,pcExInvHomeo,invConj,E,D]
  · intro t ht z hz
    change A.symm ((pcExAlexander E (t,(A z)⁻¹))⁻¹)=z
    rw[pcEx_inverted_Alexander_contains_ball E hr hE0 hE (t,A z) ht (le_of_not_gt hz),A.symm_apply_apply]
end GeneralMultibrot.ActualB14PieceQc
