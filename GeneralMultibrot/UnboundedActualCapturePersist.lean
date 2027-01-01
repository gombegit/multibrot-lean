/- Degree-general persistent inverse-ray equation, following source
Transport §3; continuity is proved on the true moving polynomial fibers. -/
module
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualCapturePersist
set_option maxHeartbeats 1600000

theorem actual_continuous_power_root {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d:ℕ} (hd:0<d) {S:Set V} (hS:IsOpen S) (hSc:Convex ℝ S)
    {g:V→ℂ} (hg:ContinuousOn g S) (h0:∀x∈S,g x≠0)
    {a:V} (ha:a∈S) {b:ℂ} (hb:b^d=g a):
    ∃ y:V→ℂ,ContinuousOn y S∧y a=b∧∀x∈S,y x^d=g x:=by
  haveI:ContractibleSpace S:=hSc.contractibleSpace ⟨a,ha⟩
  have hs:IsSimplyConnected S:=by unfold IsSimplyConnected;infer_instance
  obtain ⟨L,hL,hLe⟩:=Complex.exists_continuousOn_eqOn_exp_comp hs hS hg
    (by rintro ⟨x,hx,he⟩;exact h0 x hx he)
  refine ⟨fun x=>b*exp ((L x-L a)/(d:ℂ)),continuousOn_const.mul ((hL.sub continuousOn_const).div_const _).cexp,by simp,?_⟩
  intro x hx
  have hd':(d:ℂ)≠0:=Nat.cast_ne_zero.2 hd.ne'
  have e1:exp (L x)=g x:=hLe hx
  have e2:exp (L a)=g a:=hLe ha
  rw [mul_pow,←exp_nat_mul,hb,
    show (d:ℂ)*((L x-L a)/(d:ℂ))=L x-L a by field_simp,
    exp_sub,e1,e2,mul_div_cancel₀ _ (h0 a ha)]

theorem actual_continuous_iterate_root {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d:ℕ} (hd:0<d) (n:ℕ) {S:Set V} (hS:IsOpen S) (hSc:Convex ℝ S)
    {c g:V→ℂ} (hc:ContinuousOn c S) (hg:ContinuousOn g S)
    (hAvoid:∀s∈S,g s∉criticalValueSet d (c s) n)
    {a:V} (ha:a∈S) {x:ℂ} (hx:(criticalIter d (c a))^[n] x=g a):
    ∃ R:V→ℂ,ContinuousOn R S∧R a=x∧∀s∈S,(criticalIter d (c s))^[n] (R s)=g s:=by
  induction n generalizing g with
  | zero=>exact ⟨g,hg,by simpa using hx.symm,by simp⟩
  | succ n ih=>
    let z₀:ℂ:=(criticalIter d (c a))^[n] x
    have hz:z₀^d=g a-c a:=by
      rw [iterate_succ_apply'] at hx
      change z₀^d+c a=g a at hx
      exact eq_sub_iff_add_eq.2 hx
    have h0:∀s∈S,g s-c s≠0:=fun s hs he=>
      avoids_criticalValue_of_avoids_iterate hd (hAvoid s hs) (sub_eq_zero.1 he)
    obtain ⟨q,hqc,hq0,hqP⟩:=actual_continuous_power_root hd hS hSc (hg.sub hc) h0 ha hz
    have hqEq:∀s∈S,criticalIter d (c s) (q s)=g s:=by
      intro s hs
      change q s^d+c s=g s
      rw [hqP s hs,Pi.sub_apply,sub_add_cancel]
    have hqAvoid:∀s∈S,q s∉criticalValueSet d (c s) n:=
      fun s hs=>preimage_avoids_earlier (hAvoid s hs) (hqEq s hs)
    obtain ⟨R,hRc,hR0,hRP⟩:=ih hqc hqAvoid hq0.symm
    refine ⟨R,hRc,hR0,fun s hs=>?_⟩
    rw [iterate_succ_apply',hRP s hs,hqEq s hs]

/-- A physical inverse return branch and an arbitrary jointly continuous
path from its fixed point to an exterior ray point determine the lifted
ray over the entire convex parameter disk, not merely along one slice. -/
theorem actual_persistent_capture_equation {d:ℕ} (hd:0<d)
    {S:Set ℂ} (hS:IsOpen S) (hSc:Convex ℝ S) {s₀:ℂ} (hs₀:s₀∈S)
    {c α:ℂ→ℂ} (hc:ContinuousOn c S) (hα:ContinuousOn α S)
    {n:ℕ} (hαF:∀s∈S,(criticalIter d (c s))^[n] (α s)=α s)
    {U:ℂ→Set ℂ} {g:ℂ→ℂ→ℂ}
    (hg:∀s∈S,ContinuousOn (g s) (U s))
    (hgi:∀s∈S,∀z∈U s,(criticalIter d (c s))^[n] (g s z)=z)
    (hgα:∀s∈S,g s (α s)=α s)
    (hav:∀s∈S,∀z∈U s,z∉criticalValueSet d (c s) n)
    {y₁ y₂:ℂ→ℂ} (hy₂:ContinuousOn y₂ S)
    (hback:∀s∈S,(criticalIter d (c s))^[n] (y₂ s)=y₁ s)
    {Γ:ℂ×ℝ→ℂ} (hΓ:ContinuousOn Γ (S ×ˢ univ))
    (hΓU:∀s∈S,∀t,Γ (s,t)∈U s)
    (hΓ0:∀s∈S,Γ (s,0)=α s)
    (hΓ1:∀s∈S,Γ (s,1)=y₁ s)
    (h₀:g s₀ (y₁ s₀)=y₂ s₀):
    ∀s∈S,g s (y₁ s)=y₂ s:=by
  have hS':IsOpen (S ×ˢ (univ:Set ℝ)):=hS.prod isOpen_univ
  have hSc':Convex ℝ (S ×ˢ (univ:Set ℝ)):=hSc.prod convex_univ
  have hcc:ContinuousOn (fun p:ℂ×ℝ=>c p.1) (S ×ˢ univ):=
    hc.comp continuousOn_fst fun p hp=>hp.1
  obtain ⟨L,hL,hL0,hLe⟩:=actual_continuous_iterate_root hd n hS' hSc' hcc hΓ
    (fun p hp=>hav p.1 hp.1 _ (hΓU p.1 hp.1 p.2))
    (a:=(s₀,0)) ⟨hs₀,trivial⟩ (x:=α s₀) (by rw [hΓ0 s₀ hs₀];exact hαF s₀ hs₀)
  have hsl:∀s∈S,L (s,0)=α s:=by
    intro s hs
    exact moving_iterate_roots_eqOn hd n (c:=c) (g:=α) hSc.isPreconnected hc
      (hL.comp (by fun_prop) fun s hs=>⟨hs,trivial⟩) hα
      (fun s hs=>(hLe (s,0) ⟨hs,trivial⟩).trans (hΓ0 s hs)) hαF
      (fun s hs=>by rw [←hΓ0 s hs];exact hav s hs _ (hΓU s hs 0))
      hs₀ hL0 hs
  have hpath:∀s∈S,L (s,1)=g s (y₁ s):=by
    intro s hs
    have hΓs:ContinuousOn (fun t:ℝ=>Γ (s,t)) univ:=hΓ.comp (by fun_prop) fun t _=>⟨hs,trivial⟩
    have hEq:=moving_iterate_roots_eqOn hd n (c:=fun _:ℝ=>c s) (g:=fun t=>Γ (s,t))
      isPreconnected_univ continuousOn_const
      (r:=fun t=>L (s,t)) (r':=fun t=>g s (Γ (s,t)))
      (hL.comp (by fun_prop) fun t _=>⟨hs,trivial⟩)
      ((hg s hs).comp hΓs fun t _=>hΓU s hs t)
      (fun t _=>hLe (s,t) ⟨hs,trivial⟩)
      (fun t _=>hgi s hs _ (hΓU s hs t))
      (fun t _=>hav s hs _ (hΓU s hs t))
      (y:=0) trivial (by simp only [hsl s hs,hΓ0 s hs,hgα s hs]) (mem_univ (1:ℝ))
    simpa only [hΓ1 s hs] using hEq
  have hend:ContinuousOn (fun s=>L (s,1)) S:=hL.comp (by fun_prop) fun s hs=>⟨hs,trivial⟩
  intro s hs
  rw [←hpath s hs]
  exact moving_iterate_roots_eqOn hd n (c:=c) (g:=y₁) hSc.isPreconnected hc hend hy₂
    (fun s hs=>(hLe (s,1) ⟨hs,trivial⟩).trans (hΓ1 s hs)) hback
    (fun s hs=>by rw [←hΓ1 s hs];exact hav s hs _ (hΓU s hs 1))
    hs₀ (by rw [hpath s₀ hs₀,h₀]) hs

end GeneralMultibrot.UnboundedActualCapturePersist
