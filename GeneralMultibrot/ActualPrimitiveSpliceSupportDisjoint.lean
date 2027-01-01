/- Exact pairwise disjointness of the physical compact center splices
when their original embedded proper paths are pairwise disjoint and
use the SAME collar cut radius on each physical center disk. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
namespace GeneralMultibrot.ActualPrimitiveSpliceSupportDisjoint
set_option maxHeartbeats 3000000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B ρ:ι→ℝ)
def Middle (β:J→ext E)(z:ℂ):Prop:=(∃t:J,z=(β t:ℂ))∧∀k,ρ k≤‖(E k).symm z‖
def Spoke (β:J→ext E)(z:ℂ):Prop:=
  ∃(k:ι)(t:J)(s:ℝ),0<s∧s<ρ k∧‖(E k).symm (β t:ℂ)‖=ρ k∧
    z=E k ((s:ℂ)*phasePart ((E k).symm (β t:ℂ)))
variable {β:J→ext E}
lemma spoke_norm {z:ℂ}{k:ι}{t:J}{s:ℝ}(hs:0<s)
    (he:z=E k ((s:ℂ)*phasePart ((E k).symm (β t:ℂ)))):‖(E k).symm z‖=s:=by
  have hn:(E k).symm (β t:ℂ)≠0:=qL_ne E β k t
  rw [he,(E k).symm_apply_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    norm_phasePart hn,mul_one]
variable (hρ:∀k,1<ρ k∧ρ k≤B k)
variable (hDis:Pairwise (Disjoint on broad E B))
include hρ in
theorem actual_splice_support (β:J→ext E)(i j:ι)(l r:J)(hLR:(l:ℝ)<r)
    (hl:‖(E i).symm (β l:ℂ)‖=ρ i)(hr:‖(E j).symm (β r:ℂ)‖=ρ j)
    (hMid:∀t:J,(l:ℝ)≤t→(t:ℝ)≤r→∀k,ρ k≤‖(E k).symm (β t:ℂ)‖)
    (t:I₀):
    Middle E ρ β (value E ρ β i j l r hLR t) ∨
      Spoke E ρ β (value E ρ β i j l r hLR t):=by
  by_cases hL:(t:ℝ)<l
  · right
    have hNorm:=strict_left E B ρ β i j l r hLR hρ hL
    rw [valL E ρ β i j l r hLR hL,norm_left E B ρ β i l hρ] at hNorm
    have hPos:0<A ρ i l t:=by unfold A;positivity [sub_pos.2 (hρ i).1,t.property.1,l.property.1]
    refine ⟨i,l,A ρ i l t,hPos,hNorm,hl,?_⟩
    exact valL E ρ β i j l r hLR hL
  by_cases hR:(r:ℝ)<t
  · right
    have hNorm:=strict_right E B ρ β i j l r hLR hρ hR
    rw [valR E ρ β i j l r hLR hR,norm_right E B ρ β j r hρ] at hNorm
    have hPos:0<Z ρ j r t:=by unfold Z;positivity [sub_pos.2 (hρ j).1,t.property.2,r.property.2]
    refine ⟨j,r,Z ρ j r t,hPos,hNorm,hr,?_⟩
    exact valR E ρ β i j l r hLR hR
  left
  have hM:(l:ℝ)≤t∧(t:ℝ)≤r:=⟨le_of_not_gt hL,le_of_not_gt hR⟩
  exact ⟨⟨inJ l r t hM,valM E B ρ β i j l r hLR hρ hl hM⟩,
    middle_norm E B ρ β i j l r hLR hρ hl hMid hM⟩
include hρ hDis in
theorem actual_spokes_disjoint {β γ:J→ext E}(hD:Disjoint (range β) (range γ))
    {z:ℂ}(hS:Spoke E ρ β z)(hT:Spoke E ρ γ z):False:=by
  obtain ⟨k,t,s,hs,hSR,hCut,he⟩:=hS
  obtain ⟨k',u,s',hs',hSR',hCut',he'⟩:=hT
  have hN:=spoke_norm E (β:=β) hs he
  have hN':=spoke_norm E (β:=γ) hs' he'
  by_cases hk:k=k'
  · subst k'
    have hS:s=s':=hN.symm.trans hN'
    have hEq: (s:ℂ)*phasePart ((E k).symm (β t:ℂ))=
        (s':ℂ)*phasePart ((E k).symm (γ u:ℂ)) := (E k).injective (he.symm.trans he')
    rw [←hS] at hEq
    have hEq':phasePart ((E k).symm (β t:ℂ))=phasePart ((E k).symm (γ u:ℂ)):=
      mul_left_cancel₀ (show (s:ℂ)≠0 by exact_mod_cast hs.ne') hEq
    unfold phasePart at hEq'
    rw [hCut,hCut'] at hEq'
    have hRaw:(β t:ℂ)=(γ u:ℂ):=(E k).symm.injective
      (mul_left_cancel₀ (inv_ne_zero (show (ρ k:ℂ)≠0 by exact_mod_cast (zero_lt_one.trans (hρ k).1).ne')) hEq')
    have hh:β t=γ u:=Subtype.ext hRaw
    exact disjoint_left.1 hD ⟨t,rfl⟩ ⟨u,hh.symm⟩
  · have hBK:z∈broad E B k:=(mem_broad_iff E B k z).2 (by rw [hN];exact hSR.le.trans (hρ k).2)
    have hBK':z∈broad E B k':=(mem_broad_iff E B k' z).2 (by rw [hN'];exact hSR'.le.trans (hρ k').2)
    exact disjoint_left.1 (hDis hk) hBK hBK'
theorem actual_middle_spoke_disjoint {β γ:J→ext E}{z:ℂ}
    (hM:Middle E ρ β z)(hS:Spoke E ρ γ z):False:=by
  obtain ⟨k,t,s,hs,hSR,hCut,he⟩:=hS
  have hh:=hM.2 k
  rw [spoke_norm E (β:=γ) hs he] at hh
  exact hSR.not_ge hh
include hρ hDis in
theorem actual_splice_disjoint_of_support {β γ:J→ext E}(hD:Disjoint (range β) (range γ))
    {f g:I₀→ℂ}(hf:∀t,Middle E ρ β (f t)∨Spoke E ρ β (f t))
    (hg:∀t,Middle E ρ γ (g t)∨Spoke E ρ γ (g t)):Disjoint (range f) (range g):=by
  apply disjoint_left.2
  intro z hz hz'
  obtain ⟨t,rfl⟩:=hz
  obtain ⟨u,hu⟩:=hz'
  rcases hf t with hM|hS
  · rcases hg u with hM'|hS'
    · obtain ⟨v,hv⟩:=hM.1
      obtain ⟨w,hw⟩:=hM'.1
      have hh:β v=γ w:=Subtype.ext (hv.symm.trans (hu.symm.trans hw))
      exact disjoint_left.1 hD ⟨v,rfl⟩ ⟨w,hh.symm⟩
    · exact actual_middle_spoke_disjoint E ρ hM (hu ▸ hS')
  · rcases hg u with hM'|hS'
    · exact actual_middle_spoke_disjoint E ρ (hu ▸ hM') hS
    · exact actual_spokes_disjoint E B ρ hρ hDis hD hS (hu ▸ hS')
end GeneralMultibrot.ActualPrimitiveSpliceSupportDisjoint
#print axioms GeneralMultibrot.ActualPrimitiveSpliceSupportDisjoint.actual_splice_support
#print axioms GeneralMultibrot.ActualPrimitiveSpliceSupportDisjoint.actual_splice_disjoint_of_support
