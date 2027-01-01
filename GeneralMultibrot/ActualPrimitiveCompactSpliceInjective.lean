/-
Actual compact representative injectivity after last/first radial
cutoff. Distinct apparent endpoints on the same physical center disk
are handled explicitly using the same cutoff radius and injectivity
of the original proper arc. No separate disjointness premise for the
radial spokes is assumed.
-/
module
public import GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
public import GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
@[expose] public section
noncomputable section
open Set Metric Topology Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
namespace GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
set_option maxHeartbeats 3000000
variable {ι:Type*}
variable (E:ι→ℂ≃ₜℂ)(B ρ:ι→ℝ)(β:J→ext E)
variable (i j:ι)(l r:J)(hLR:(l:ℝ)<r)(hρ:∀k,1<ρ k∧ρ k≤B k)
variable (hDis:Pairwise (Disjoint on broad E B))
variable (hl:‖(E i).symm (β l:ℂ)‖=ρ i)(hr:‖(E j).symm (β r:ℂ)‖=ρ j)
variable (hβI:Injective β)
variable (hMid:∀t:J,(l:ℝ)≤t→(t:ℝ)≤r→∀k,ρ k≤‖(E k).symm (β t:ℂ)‖)
local notation "v" => value E ρ β i j l r hLR

include hρ in
lemma norm_left (t:I₀):‖(E i).symm (leftCompact E ρ β i l t)‖=A ρ i l t:=by
  have hA:0≤A ρ i l t:=by unfold A;positivity [sub_pos.2 (hρ i).1,t.property.1,l.property.1]
  unfold leftCompact
  rw [(E i).symm_apply_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
  have hn:(E i).symm (β l:ℂ)≠0:=qL_ne E β i l
  rw [norm_phasePart hn,mul_one]
include hρ in
lemma norm_right (t:I₀):‖(E j).symm (rightCompact E ρ β j r t)‖=Z ρ j r t:=by
  have hZ:0≤Z ρ j r t:=by unfold Z;positivity [sub_pos.2 (hρ j).1,t.property.2,r.property.2]
  unfold rightCompact
  rw [(E j).symm_apply_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hZ]
  have hn:(E j).symm (β r:ℂ)≠0:=qL_ne E β j r
  rw [norm_phasePart hn,mul_one]

lemma valL {t:I₀}(ht:(t:ℝ)<l):v t=leftCompact E ρ β i l t:=by unfold value;rw [if_pos ht.le]
lemma valR {t:I₀}(ht:(r:ℝ)<t):v t=rightCompact E ρ β j r t:=by
  unfold value
  rw [if_neg (hLR.trans ht).not_ge,if_neg ht.not_ge]
def inJ(t:I₀)(ht:(l:ℝ)≤t∧(t:ℝ)≤r):J:=⟨t,l.property.1.trans_le ht.1,ht.2.trans_lt r.property.2⟩
include hρ hl in
lemma valM {t:I₀}(ht:(l:ℝ)≤t∧(t:ℝ)≤r):v t=(β (inJ l r t ht):ℂ):=by
  have hE:clos (inJ l r t ht)=t:=Subtype.ext rfl
  calc
    v t=v (clos (inJ l r t ht)):=congrArg v hE.symm
    _=(β (inJ l r t ht):ℂ):=value_middle E B ρ β i j l r hLR hρ hl (show (inJ l r t ht:ℝ)∈Icc (l:ℝ) (r:ℝ) from ht)

include hρ in
lemma strict_left {t:I₀}(ht:(t:ℝ)<l):‖(E i).symm (v t)‖<ρ i:=by
  rw [valL E ρ β i j l r hLR ht,norm_left E B ρ β i l hρ]
  unfold A
  have hh:(t:ℝ)/(l:ℝ)<1:=(div_lt_one l.property.1).2 ht
  nlinarith only [mul_lt_mul_of_pos_left hh (sub_pos.2 (hρ i).1)]
include hρ in
lemma strict_right {t:I₀}(ht:(r:ℝ)<t):‖(E j).symm (v t)‖<ρ j:=by
  rw [valR E ρ β i j l r hLR ht,norm_right E B ρ β j r hρ]
  unfold Z
  have hh:(1-(t:ℝ))/(1-(r:ℝ))<1:=(div_lt_one (sub_pos.2 r.property.2)).2 (sub_lt_sub_left ht _)
  nlinarith only [mul_lt_mul_of_pos_left hh (sub_pos.2 (hρ j).1)]

include hρ in
lemma same_left {s t:I₀}(hs:(s:ℝ)<l)(ht:(t:ℝ)<l)(he:v s=v t):s=t:=by
  have h:=congrArg (fun z:ℂ=>‖(E i).symm z‖) he
  rw [valL E ρ β i j l r hLR hs,valL E ρ β i j l r hLR ht,
    norm_left E B ρ β i l hρ,norm_left E B ρ β i l hρ] at h
  have hPos:0<(ρ i-1)/(l:ℝ):=div_pos (sub_pos.2 (hρ i).1) l.property.1
  unfold A at h
  apply Subtype.ext
  have hh:((s:ℝ)/(l:ℝ))=((t:ℝ)/(l:ℝ)):=mul_left_cancel₀ (sub_pos.2 (hρ i).1).ne' (add_left_cancel h)
  exact (div_left_inj' l.property.1.ne').mp hh
include hρ in
lemma same_right {s t:I₀}(hs:(r:ℝ)<s)(ht:(r:ℝ)<t)(he:v s=v t):s=t:=by
  have h:=congrArg (fun z:ℂ=>‖(E j).symm z‖) he
  rw [valR E ρ β i j l r hLR hs,valR E ρ β i j l r hLR ht,
    norm_right E B ρ β j r hρ,norm_right E B ρ β j r hρ] at h
  have hPos:0<(ρ j-1)/(1-(r:ℝ)):=div_pos (sub_pos.2 (hρ j).1) (sub_pos.2 r.property.2)
  unfold Z at h
  have hh:((1-(s:ℝ))/(1-(r:ℝ)))=((1-(t:ℝ))/(1-(r:ℝ))):=mul_left_cancel₀ (sub_pos.2 (hρ j).1).ne' (add_left_cancel h)
  have he:1-(s:ℝ)=1-(t:ℝ):=(div_left_inj' (sub_pos.2 r.property.2).ne').mp hh
  apply Subtype.ext
  linarith

include hρ hDis hl hr hβI in
lemma no_left_right {s t:I₀}(hs:(s:ℝ)<l)(ht:(r:ℝ)<t)(he:v s=v t):False:=by
  by_cases hij:i=j
  · subst j
    have he':leftCompact E ρ β i l s=rightCompact E ρ β i r t:=by
      rw [←valL E ρ β i i l r hLR hs,←valR E ρ β i i l r hLR ht]
      exact he
    have hNorm:=congrArg (fun z:ℂ=>‖(E i).symm z‖) he'
    rw [norm_left E B ρ β i l hρ,norm_right E B ρ β i r hρ] at hNorm
    have hA:0<A ρ i l s:=by unfold A;positivity [sub_pos.2 (hρ i).1,s.property.1,l.property.1]
    have he'' := (E i).injective he'
    change (A ρ i l s:ℂ)*phasePart ((E i).symm (β l:ℂ))=
      (Z ρ i r t:ℂ)*phasePart ((E i).symm (β r:ℂ)) at he''
    rw [←hNorm] at he''
    have hPhase:=mul_left_cancel₀ (show (A ρ i l s:ℂ)≠0 by exact_mod_cast hA.ne') he''
    have hQ:((E i).symm (β l:ℂ))=((E i).symm (β r:ℂ)):=by
      unfold phasePart at hPhase
      rw [hl,hr] at hPhase
      exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast (zero_lt_one.trans (hρ i).1).ne')) hPhase
    exact hLR.ne (congrArg Subtype.val (hβI (Subtype.ext ((E i).symm.injective hQ))))
  · have hS: v s∈broad E B i:=(mem_broad_iff E B i _).2 ((strict_left E B ρ β i j l r hLR hρ hs).le.trans (hρ i).2)
    have hT: v t∈broad E B j:=(mem_broad_iff E B j _).2 ((strict_right E B ρ β i j l r hLR hρ ht).le.trans (hρ j).2)
    exact disjoint_left.1 (hDis hij) hS (he.symm ▸ hT)

include hρ hl hMid in
lemma middle_norm {t:I₀}(ht:(l:ℝ)≤t∧(t:ℝ)≤r)(k:ι):ρ k≤‖(E k).symm (v t)‖:=by
  rw [valM E B ρ β i j l r hLR hρ hl ht]
  exact hMid (inJ l r t ht) ht.1 ht.2 k

include hρ hDis hl hr hβI hMid in
theorem actual_value_injective:Injective v:=by
  intro s t he
  by_cases hs:(s:ℝ)<l
  · by_cases ht:(t:ℝ)<l
    · exact same_left E B ρ β i j l r hLR hρ hs ht he
    by_cases htR:(r:ℝ)<t
    · exact False.elim (no_left_right E B ρ β i j l r hLR hρ hDis hl hr hβI hs htR he)
    have hlt:=strict_left E B ρ β i j l r hLR hρ hs
    rw [he] at hlt
    exact False.elim (hlt.not_ge (middle_norm E B ρ β i j l r hLR hρ hl hMid
      ⟨le_of_not_gt ht,le_of_not_gt htR⟩ i))
  by_cases hsR:(r:ℝ)<s
  · by_cases ht:(t:ℝ)<l
    · exact False.elim (no_left_right E B ρ β i j l r hLR hρ hDis hl hr hβI ht hsR he.symm)
    by_cases htR:(r:ℝ)<t
    · exact same_right E B ρ β i j l r hLR hρ hsR htR he
    have hlt:=strict_right E B ρ β i j l r hLR hρ hsR
    rw [he] at hlt
    exact False.elim (hlt.not_ge (middle_norm E B ρ β i j l r hLR hρ hl hMid
      ⟨le_of_not_gt ht,le_of_not_gt htR⟩ j))
  have hsM:(l:ℝ)≤s∧(s:ℝ)≤r:=⟨le_of_not_gt hs,le_of_not_gt hsR⟩
  by_cases ht:(t:ℝ)<l
  · have hlt:=strict_left E B ρ β i j l r hLR hρ ht
    rw [←he] at hlt
    exact False.elim (hlt.not_ge (middle_norm E B ρ β i j l r hLR hρ hl hMid hsM i))
  by_cases htR:(r:ℝ)<t
  · have hlt:=strict_right E B ρ β i j l r hLR hρ htR
    rw [←he] at hlt
    exact False.elim (hlt.not_ge (middle_norm E B ρ β i j l r hLR hρ hl hMid hsM j))
  have htM:(l:ℝ)≤t∧(t:ℝ)≤r:=⟨le_of_not_gt ht,le_of_not_gt htR⟩
  rw [valM E B ρ β i j l r hLR hρ hl hsM,
    valM E B ρ β i j l r hLR hρ hl htM] at he
  exact Subtype.ext (congrArg (fun x:J=>(x:ℝ)) (hβI (Subtype.ext he)))
end GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
#print axioms GeneralMultibrot.ActualPrimitiveCompactSpliceInjective.actual_value_injective
