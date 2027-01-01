/- Replace only the finite raw middle of a literal physical
attached source path. Both entire actual old tails are fixed
pointwise. An ordinary fixed-end raw homotopy confined to the
older exterior therefore yields an actual proper homotopy there;
if the detoured raw middle and unchanged tails avoid all finer
cores, the endpoint path is itself a true finer proper path. -/
module
public import GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
public import GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
public import GeneralMultibrot.ActualPrimitivePHomJoinRecovery
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleTime middleAt middleAt_val actual_proper_open_tail)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (actual_uniform_proper)
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
namespace GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour
set_option maxHeartbeats 3200000

def leftCut:J:=⟨1/3,by norm_num,by norm_num⟩
def rightCut:J:=⟨2/3,by norm_num,by norm_num⟩
theorem leftCut_lt_rightCut:(leftCut:ℝ)<rightCut:=by norm_num [leftCut,rightCut]
theorem middleTime_cont:Continuous middleTime:=continuous_projIcc.comp (by fun_prop)
theorem middleAt_zero:middleAt 0=leftCut:=by apply Subtype.ext;norm_num [middleAt,leftCut]
theorem middleAt_one:middleAt 1=rightCut:=by apply Subtype.ext;norm_num [middleAt,rightCut]
theorem middleTime_left:middleTime leftCut=0:=by
  apply Subtype.ext
  change (projIcc 0 1 zero_le_one (3*(1/3:ℝ)-1):ℝ)=0
  rw [show 3*(1/3:ℝ)-1=0 by norm_num,projIcc_of_mem zero_le_one (by simp : (0:ℝ)∈Icc 0 1)]
theorem middleTime_right:middleTime rightCut=1:=by
  apply Subtype.ext
  change (projIcc 0 1 zero_le_one (3*(2/3:ℝ)-1):ℝ)=1
  rw [show 3*(2/3:ℝ)-1=1 by norm_num,projIcc_of_mem zero_le_one (by simp : (1:ℝ)∈Icc 0 1)]
theorem middleAt_inverse(t:J)(ht₀:(1/3:ℝ)≤t)(ht₁:(t:ℝ)≤2/3):
    middleAt (middleTime t)=t:=by
  have hI:(3*(t:ℝ)-1)∈Icc (0:ℝ) 1:=⟨by linarith,by linarith⟩
  apply Subtype.ext
  change (1+(projIcc 0 1 zero_le_one (3*(t:ℝ)-1):ℝ))/3=(t:ℝ)
  rw [projIcc_of_mem zero_le_one hI];ring

variable {Xold Xfine:Set ℂ}(hSub:Xfine⊆Xold)
variable (β:J→Xold)(hβ:IsProperMap β)
variable (γ δ:C(I₀,ℂ))(hMiddle:∀u:I₀,(β (middleAt u):ℂ)=γ u)
variable (hFin:∀u:I₀,δ u∈Xfine)
variable (hTails:∀t:J,(t:ℝ)≤1/3∨2/3≤(t:ℝ)→(β t:ℂ)∈Xfine)
variable (H:C(I₀×I₀,ℂ))(hH:∀z,H z∈Xold)
variable (h0:∀t:I₀,H (0,t)=γ t)(h1:∀t:I₀,H (1,t)=δ t)
variable (hL:∀s:I₀,H (s,0)=γ 0)(hR:∀s:I₀,H (s,1)=γ 1)

def inclusion(z:Xfine):Xold:=⟨z,hSub z.property⟩
theorem inclusion_cont:Continuous (inclusion hSub):=continuous_subtype_val.subtype_mk _
def mix(z:I₀×J):ℂ:=
  if (z.2:ℝ)≤1/3 then (β z.2:ℂ) else
  if (z.2:ℝ)≤2/3 then H (z.1,middleTime z.2) else (β z.2:ℂ)

include hMiddle hL hR in
theorem mix_middle(s:I₀)(t:J)(ht₀:(1/3:ℝ)≤t)(ht₁:(t:ℝ)≤2/3):
    mix β H (s,t)=H (s,middleTime t):=by
  unfold mix
  by_cases he:(t:ℝ)≤1/3
  · have he':t=leftCut:=Subtype.ext (le_antisymm he ht₀)
    subst t
    rw [if_pos (show (leftCut:ℝ)≤1/3 from le_rfl),middleTime_left,hL]
    simpa only [middleAt_zero] using hMiddle 0
  · rw [if_neg he,if_pos ht₁]
include hβ hMiddle hL hR in
theorem mix_cont:Continuous (mix β H):=by
  have hβc:Continuous (fun z:I₀×J=>(β z.2:ℂ)):=continuous_subtype_val.comp (hβ.continuous.comp continuous_snd)
  have hM:Continuous (fun z:I₀×J=>H (z.1,middleTime z.2)):=H.continuous.comp (continuous_fst.prodMk (middleTime_cont.comp continuous_snd))
  unfold mix
  refine Continuous.if_le hβc (Continuous.if_le hM hβc (continuous_subtype_val.comp continuous_snd) continuous_const ?_)
    (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  · rintro ⟨s,t⟩ ht
    have he:t=rightCut:=Subtype.ext ht
    subst t
    rw [middleTime_right,hR]
    simpa only [middleAt_one] using (hMiddle 1).symm
  · rintro ⟨s,t⟩ ht
    have he:t=leftCut:=Subtype.ext ht
    subst t
    rw [if_pos (show (leftCut:ℝ)≤2/3 by norm_num [leftCut]),middleTime_left,hL]
    simpa only [middleAt_zero] using hMiddle 0

include hH in
theorem mix_old(z:I₀×J):mix β H z∈Xold:=by
  unfold mix
  split_ifs
  · exact (β z.2).property
  · exact hH _
  · exact (β z.2).property

include hFin hTails h1 in
theorem mix_final_fine(t:J):mix β H (1,t)∈Xfine:=by
  unfold mix
  split_ifs with hL hR
  · exact hTails t (Or.inl hL)
  · rw [h1];exact hFin _
  · exact hTails t (Or.inr (le_of_not_ge hR))

include hMiddle h0 in
theorem mix_initial(t:J):mix β H (0,t)=β t:=by
  unfold mix
  split_ifs with hL hR
  · rfl
  · rw [h0]
    have he:=hMiddle (middleTime t)
    rw [middleAt_inverse t (not_le.1 hL).le hR] at he
    exact he.symm
  · rfl

include hMiddle h1 hL hR in
theorem mix_final_middle(u:I₀):mix β H (1,middleAt u)=δ u:=by
  rw [mix_middle β γ hMiddle H hL hR 1 _ (by change (1/3:ℝ)≤(1+(u:ℝ))/3;linarith [u.property.1])
    (by change (1+(u:ℝ))/3≤2/3;linarith [u.property.2]),middleAt_val,h1]

include hβ hMiddle hFin hTails hH h0 h1 hL hR in
theorem actual_attached_middle_detour:
    ∃β':J→Xfine,IsProperMap β'∧
      (∀t:J,(t:ℝ)≤1/3∨2/3≤(t:ℝ)→(β' t:ℂ)=β t)∧
      (∀u:I₀,(β' (middleAt u):ℂ)=δ u)∧
      PHom β (inclusion hSub ∘β'):=by
  let A:I₀×J→Xold:=fun z=>⟨mix β H z,mix_old β H hH z⟩
  have hc:Continuous A:=(mix_cont β hβ γ hMiddle H hL hR).subtype_mk _
  have hEq(s:I₀)(t:J)(ht:(t:ℝ)≤1/3∨2/3≤(t:ℝ)):A (s,t)=β t:=by
    apply Subtype.ext
    change mix β H (s,t)=β t
    rcases ht with ht|ht
    · unfold mix;rw [if_pos ht]
    · by_cases h:t=rightCut
      · subst t
        rw [mix_middle β γ hMiddle H hL hR s rightCut (by norm_num [rightCut]) le_rfl,middleTime_right,hR]
        simpa only [middleAt_one] using (hMiddle 1).symm
      · have hlt:2/3<(t:ℝ):=lt_of_le_of_ne ht (fun e=>h (Subtype.ext e.symm))
        unfold mix
        rw [if_neg (by linarith:¬(t:ℝ)≤1/3),if_neg hlt.not_ge]
  have hConst:IsProperMap (fun z:I₀×J=>β z.2):=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hβ.continuous.comp continuous_snd,fun S hS=>?_⟩
    change IsCompact (Prod.snd ⁻¹'(β ⁻¹' S))
    have he:Prod.snd ⁻¹'(β ⁻¹' S)=(univ:Set I₀)×ˢ(β ⁻¹' S):=by ext z;simp
    rw [he];exact isCompact_univ.prod (hβ.isCompact_preimage hS)
  have hA:IsProperMap A:=by
    apply actual_uniform_proper A hc
    intro C hC
    obtain ⟨ε,hε,hAvoid⟩:=proper_avoids_uniform (fun z:I₀×J=>β z.2) hConst hC
    let e:=min ε (1/3:ℝ)
    refine ⟨e,lt_min hε (by norm_num),?_⟩
    intro s t ht
    have ht':(t:ℝ)<ε∨1-ε<(t:ℝ):=by
      rcases ht with h|h
      · exact Or.inl (h.trans_le (min_le_left _ _))
      · exact Or.inr (lt_of_le_of_lt (sub_le_sub_left (min_le_left ε (1/3:ℝ)) 1) h)
    have hFar:(t:ℝ)≤1/3∨2/3≤(t:ℝ):=by
      rcases ht with h|h
      · exact Or.inl (h.le.trans (min_le_right _ _))
      · exact Or.inr (by have :=min_le_right ε (1/3:ℝ);dsimp [e] at h;linarith)
    rw [hEq s t hFar]
    exact hAvoid s t ht'
  let β':J→Xfine:=fun t=>⟨mix β H (1,t),mix_final_fine β δ hFin hTails H h1 t⟩
  have hβ'c:Continuous β':=((mix_cont β hβ γ hMiddle H hL hR).comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hβ'p:IsProperMap β':=by
    apply actual_proper_open_tail β' hβ'c
    intro C hC
    let C':Set Xold:=inclusion hSub ''C
    have hC':IsCompact C':=hC.image (inclusion_cont hSub)
    obtain ⟨ε,hε,hAvoid⟩:=proper_avoids_uniform (fun z:I₀×J=>β z.2) hConst hC'
    let e:=min ε (1/3:ℝ)
    refine ⟨e,lt_min hε (by norm_num),?_⟩
    intro t ht hC''
    have ht':(t:ℝ)<ε∨1-ε<(t:ℝ):=by
      rcases ht with h|h
      · exact Or.inl (h.trans_le (min_le_left _ _))
      · exact Or.inr (lt_of_le_of_lt (sub_le_sub_left (min_le_left ε (1/3:ℝ)) 1) h)
    have hFar:(t:ℝ)≤1/3∨2/3≤(t:ℝ):=by
      rcases ht with h|h
      · exact Or.inl (h.le.trans (min_le_right _ _))
      · exact Or.inr (by have :=min_le_right ε (1/3:ℝ);dsimp [e] at h;linarith)
    apply hAvoid 1 t ht'
    rw [←hEq 1 t hFar]
    exact ⟨β' t,hC'',rfl⟩
  refine ⟨β',hβ'p,fun t ht=>congrArg Subtype.val (hEq 1 t ht),mix_final_middle β γ δ hMiddle H h1 hL hR,?_⟩
  exact ⟨A,hA,fun t=>Subtype.ext (mix_initial β γ hMiddle H h0 t),fun _=>rfl⟩
end GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour
#print axioms GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour.actual_attached_middle_detour
