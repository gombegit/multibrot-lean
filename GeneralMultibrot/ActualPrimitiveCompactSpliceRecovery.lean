/-
Reconstructed actual compact center representative of one physical
retained open block. The literal original path on the cut interval
is unchanged. Only its two true low annular tails are replaced.
-/
module
public import GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
namespace GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
set_option maxHeartbeats 3000000
variable {ι:Type*}
variable (E:ι→ℂ≃ₜℂ)(B ρ:ι→ℝ)(β:J→ext E)
variable (i j:ι)(l r:J)(hLR:(l:ℝ)<r)
variable (hρ:∀k,1<ρ k∧ρ k≤B k)
variable (hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (hl:‖(E i).symm (β l:ℂ)‖=ρ i)(hr:‖(E j).symm (β r:ℂ)‖=ρ j)
variable (hβ:Continuous β)
variable (hL:∀t:J,(t:ℝ)≤l→(β t:ℂ)∈broad E B i)
variable (hR:∀t:J,(r:ℝ)≤t→(β t:ℂ)∈broad E B j)

def clipped (t:I₀):J:=⟨projIcc (l:ℝ) (r:ℝ) hLR.le (t:ℝ),
  l.property.1.trans_le (projIcc (l:ℝ) (r:ℝ) hLR.le (t:ℝ)).property.1,
  (projIcc (l:ℝ) (r:ℝ) hLR.le (t:ℝ)).property.2.trans_lt r.property.2⟩

lemma clipped_cont:Continuous (clipped l r hLR):=by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (continuous_projIcc.comp continuous_subtype_val)

lemma clipped_eq {t:I₀}(h:(t:ℝ)∈Icc (l:ℝ) (r:ℝ)):(clipped l r hLR t:ℝ)=(t:ℝ):=
  congrArg Subtype.val (projIcc_of_mem hLR.le h)
def clos(t:J):I₀:=⟨t.1,t.property.1.le,t.property.2.le⟩
@[simp] lemma clos_val (t:J):(clos t:ℝ)=(t:ℝ):=rfl
lemma clipped_clos {t:J}(h:(t:ℝ)∈Icc (l:ℝ) (r:ℝ)):clipped l r hLR (clos t)=t:=Subtype.ext (clipped_eq l r hLR h)

def A(t:I₀):ℝ:=1+(ρ i-1)*((t:ℝ)/(l:ℝ))
def Z(t:I₀):ℝ:=1+(ρ j-1)*((1-(t:ℝ))/(1-(r:ℝ)))
def leftCompact(t:I₀):ℂ:=E i ((A ρ i l t:ℂ)*phasePart ((E i).symm (β l:ℂ)))
def rightCompact(t:I₀):ℂ:=E j ((Z ρ j r t:ℂ)*phasePart ((E j).symm (β r:ℂ)))

lemma leftCompact_cont:Continuous (leftCompact E ρ β i l):=by
  have hA:Continuous (A ρ i l):=by unfold A;fun_prop
  exact (E i).continuous.comp ((Complex.continuous_ofReal.comp hA).mul_const _)
lemma rightCompact_cont:Continuous (rightCompact E ρ β j r):=by
  have hZ:Continuous (Z ρ j r):=by unfold Z;fun_prop
  exact (E j).continuous.comp ((Complex.continuous_ofReal.comp hZ).mul_const _)

include hρ hl in
lemma leftCompact_cut:leftCompact E ρ β i l (clos l)=(β l:ℂ):=by
  have hp:(l:ℝ)≠0:=l.property.1.ne'
  have he:(ρ i:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans (hρ i).1).ne'
  unfold leftCompact A
  rw [show (clos l:ℝ)=(l:ℝ) from rfl,div_self hp]
  have hR:1+(ρ i-1)*1=ρ i:=by ring
  rw [hR]
  simp [phasePart,hl,he]

include hρ hr in
lemma rightCompact_cut:rightCompact E ρ β j r (clos r)=(β r:ℂ):=by
  have hp:1-(r:ℝ)≠0:=(sub_pos.2 r.property.2).ne'
  have he:(ρ j:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans (hρ j).1).ne'
  unfold rightCompact Z
  rw [show (clos r:ℝ)=(r:ℝ) from rfl,div_self hp]
  have hR:1+(ρ j-1)*1=ρ j:=by ring
  rw [hR]
  simp [phasePart,hr,he]

def value(t:I₀):ℂ:=if (t:ℝ)≤l then leftCompact E ρ β i l t else
  if (t:ℝ)≤r then (β (clipped l r hLR t):ℂ) else rightCompact E ρ β j r t

include hβ hρ hl hr in
lemma value_cont:Continuous (value E ρ β i j l r hLR):=by
  unfold value
  refine Continuous.if_le (leftCompact_cont E ρ β i l)
    (Continuous.if_le (continuous_subtype_val.comp (hβ.comp (clipped_cont l r hLR)))
      (rightCompact_cont E ρ β j r) continuous_subtype_val continuous_const ?_) continuous_subtype_val continuous_const ?_
  · intro t ht
    have he:t=clos r:=Subtype.ext ht
    subst t
    rw [clipped_clos l r hLR ⟨hLR.le,le_rfl⟩]
    exact (rightCompact_cut E B ρ β j r hρ hr).symm
  · intro t ht
    have he:t=clos l:=Subtype.ext ht
    subst t
    rw [clos_val,if_pos hLR.le,clipped_clos l r hLR ⟨le_rfl,hLR.le⟩]
    exact leftCompact_cut E B ρ β i l hρ hl

def path:C(I₀,ℂ):=⟨value E ρ β i j l r hLR,value_cont E B ρ β i j l r hLR hρ hl hr hβ⟩

include hρ hl in
lemma value_middle {t:J}(h:(t:ℝ)∈Icc (l:ℝ) (r:ℝ)):
    value E ρ β i j l r hLR (clos t)=(β t:ℂ):=by
  unfold value
  by_cases hh:(t:ℝ)≤l
  · have he:t=l:=Subtype.ext (le_antisymm hh h.1)
    subst t
    rw [if_pos (show (clos l:ℝ)≤(l:ℝ) from le_rfl)]
    exact leftCompact_cut E B ρ β i l hρ hl
  · rw [if_neg (show ¬(clos t:ℝ)≤(l:ℝ) from hh),if_pos (show (clos t:ℝ)≤(r:ℝ) from h.2),clipped_clos l r hLR h]

lemma value_at_zero:value E ρ β i j l r hLR 0=E i (phasePart ((E i).symm (β l:ℂ))):=by
  unfold value
  rw [if_pos (show ((0:I₀):ℝ)≤(l:ℝ) from l.property.1.le)]
  simp [leftCompact,A]
lemma value_at_one:value E ρ β i j l r hLR 1=E j (phasePart ((E j).symm (β r:ℂ))):=by
  unfold value
  rw [if_neg (show ¬((1:I₀):ℝ)≤(l:ℝ) from l.property.2.not_ge),if_neg (show ¬((1:I₀):ℝ)≤(r:ℝ) from r.property.2.not_ge)]
  simp [rightCompact,Z]

include hρ hl hr in
lemma hom_one_eq (t:J):hom E ρ β i j l r (1,t)=value E ρ β i j l r hLR (clos t):=by
  unfold hom value
  by_cases h:(t:ℝ)≤l
  · rw [if_pos h,if_pos (show (clos t:ℝ)≤(l:ℝ) from h)]
    unfold left leftCompact A
    rw [radialTail_one l (qL E β i) (ρ i) t h]
    rfl
  · rw [if_neg h,if_neg (show ¬(clos t:ℝ)≤(l:ℝ) from h)]
    by_cases h':(t:ℝ)≤r
    · rw [if_pos h',if_pos (show (clos t:ℝ)≤(r:ℝ) from h'),clipped_clos l r hLR ⟨(lt_of_not_ge h).le,h'⟩]
    · rw [if_neg h',if_neg (show ¬(clos t:ℝ)≤(r:ℝ) from h')]
      unfold right rightCompact Z
      have hrev:(revJ t:ℝ)≤revJ r:=by change 1-(t:ℝ)≤1-(r:ℝ);linarith
      rw [radialTail_one _ _ _ _ hrev]
      simp [qR,revJ,clos]

include hρ hl hr in
lemma value_endpoints:
    value E ρ β i j l r hLR 0∈disk E i∧value E ρ β i j l r hLR 1∈disk E j:=by
  rw [value_at_zero,value_at_one]
  have hqL:=qL_ne E β i l
  have hqR:=qL_ne E β j r
  exact ⟨(mem_disk_iff E i _).2 (by rw [(E i).symm_apply_apply];exact (norm_phasePart hqL).le),
    (mem_disk_iff E j _).2 (by rw [(E j).symm_apply_apply];exact (norm_phasePart hqR).le)⟩

include hρ hB hDis hl hr hL hR in
lemma value_interior {t:I₀}(h0:t≠0)(h1:t≠1):value E ρ β i j l r hLR t∈ext E:=by
  let s:J:=⟨t,lt_of_le_of_ne t.property.1 (fun h=>h0 (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h=>h1 (Subtype.ext h))⟩
  have he:clos s=t:=Subtype.ext rfl
  rw [←he,←hom_one_eq E B ρ β i j l r hLR hρ hl hr]
  exact hom_mem E B ρ hB hρ hDis β i j l r hL hR (1,s)

variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε)
variable (hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<1+ε)
include hβ hLR hρ hB hDis hl hr hL hR hLow hHigh in
theorem actual_compact_radial_class:
  ∃H:I₀×J→ext E,IsProperMap H∧
    (∀t,H (0,t)=β t)∧
    (∀t,(H (1,t):ℂ)=value E ρ β i j l r hLR (clos t))∧
    ∀(s:I₀) (t:J),(t:ℝ)∈Icc (l:ℝ) (r:ℝ)→H (s,t)=β t:=by
  refine ⟨homSub E B ρ hB hρ hDis β i j l r hL hR,
    actual_splice_hom_proper E B ρ hB hρ hDis β hβ i j l r hLR hL hR hl hr hLow hHigh,
    fun t=>Subtype.ext (hom_zero E ρ β i j l r t),
    fun t=>hom_one_eq E B ρ β i j l r hLR hρ hl hr t,
    fun s t ht=>Subtype.ext (hom_middle E B ρ hρ β i j l r hl ht s)⟩
end GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
#print axioms GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery.value_cont
#print axioms GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery.value_middle
#print axioms GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery.value_endpoints
#print axioms GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery.value_interior
#print axioms GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery.actual_compact_radial_class
