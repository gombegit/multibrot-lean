/-
Actual continuous compact endpoint capping of a whole family of
proper exterior paths. Fixed common positive cut times suffice.
The two cuts may lie on the same hole at different radii; no
unwarranted simultaneous injectivity is asserted for the homotopy.
-/
module
public import GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
namespace GeneralMultibrot.ActualPrimitiveCompactCapFamily
set_option maxHeartbeats 3500000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)
def coord (i:ι)(x:ext E):ℂ:=(E i).symm (x:ℂ)
def shapeR (i:ι)(l:J)(x:ext E)(t:I₀):ℝ:=1+(‖coord E i x‖-1)*((t:ℝ)/(l:ℝ))
def shape (i:ι)(l:J)(x:ext E)(t:I₀):ℂ:=E i ((shapeR E i l x t:ℂ)*phasePart (coord E i x))
lemma coord_cont(i:ι):Continuous (coord E i):=(E i).symm.continuous.comp continuous_subtype_val
lemma coord_pos(i:ι)(x:ext E):1<‖coord E i x‖:=norm_ext E x i
lemma coord_nonzero(i:ι)(x:ext E):coord E i x≠0:=fun h=>by
  have hh:=coord_pos E i x
  rw [h,norm_zero] at hh
  norm_num at hh

lemma shape_cont(i:ι)(l:J):Continuous (fun z:(ext E)×I₀=>shape E i l z.1 z.2):=by
  have hC:Continuous (fun z:(ext E)×I₀=>coord E i z.1):=(coord_cont E i).comp continuous_fst
  have hR:Continuous (fun z:(ext E)×I₀=>shapeR E i l z.1 z.2):=by
    unfold shapeR
    exact continuous_const.add ((hC.norm.sub continuous_const).mul ((continuous_subtype_val.comp continuous_snd).div_const _))
  have hInv:=((Complex.continuous_ofReal.comp hC.norm).inv₀ (fun z=>by change (‖coord E i z.1‖:ℂ)≠0;exact_mod_cast norm_ne_zero_iff.2 (coord_nonzero E i z.1)))
  exact (E i).continuous.comp ((Complex.continuous_ofReal.comp hR).mul (hInv.mul hC))
lemma shape_cut(i:ι)(l:J)(x:ext E):shape E i l x (clos l)=(x:ℂ):=by
  unfold shape shapeR
  rw [show (clos l:ℝ)=(l:ℝ) from rfl,div_self l.property.1.ne']
  have he:1+(‖coord E i x‖-1)*1=‖coord E i x‖:=by ring
  rw [he]
  have hz:(‖coord E i x‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.2 (coord_nonzero E i x)
  have heC:(‖coord E i x‖:ℂ)*(‖coord E i x‖:ℂ)⁻¹=1:=mul_inv_cancel₀ hz
  rw [phasePart,←mul_assoc,heC,one_mul]
  exact (E i).apply_symm_apply _
lemma shape_radius(i:ι)(l:J)(x:ext E)(t:I₀):
    ‖(E i).symm (shape E i l x t)‖=shapeR E i l x t:=by
  have hp:0≤shapeR E i l x t:=by
    unfold shapeR
    positivity [sub_pos.2 (coord_pos E i x),t.property.1,l.property.1]
  unfold shape
  rw [(E i).symm_apply_apply]
  simp [Complex.norm_real,abs_of_nonneg hp,norm_phasePart (coord_nonzero E i x)]

lemma shape_zero_mem(i:ι)(l:J)(x:ext E):shape E i l x 0∈disk E i:=by
  apply (mem_disk_iff E i _).2
  rw [shape_radius]
  simp [shapeR]
lemma shape_inside (B:ι→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
    (i:ι)(l:J)(x:ext E)(hx:(x:ℂ)∈broad E B i){t:I₀}(ht:(t:ℝ)≤l)(h0:0<(t:ℝ)):
    shape E i l x t∈ext E:=by
  have hPos:1<shapeR E i l x t:=by
    unfold shapeR
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.2 (coord_pos E i x)) (div_pos h0 l.property.1))
  have hLe:shapeR E i l x t≤B i:=by
    unfold shapeR
    have h:=mul_le_mul_of_nonneg_left ((div_le_one l.property.1).2 ht) (sub_nonneg.2 (coord_pos E i x).le)
    have hx':‖coord E i x‖≤B i:=(mem_broad_iff E B i _).1 hx
    linarith only [h,hx']
  have hNorm:=shape_radius E i l x t
  have hEq:E i ((E i).symm (shape E i l x t))=shape E i l x t:=(E i).apply_symm_apply _
  rw [←hEq]
  exact exterior_of_annulus E B hB hDis i (hNorm.symm ▸ hPos) (hNorm.symm ▸ hLe)

def reverseI(t:I₀):I₀:=⟨1-(t:ℝ),sub_nonneg.2 t.property.2,sub_le_self _ t.property.1⟩
lemma reverseI_cont:Continuous reverseI:=by apply Continuous.subtype_mk;fun_prop
@[simp] lemma reverseI_zero:reverseI 0=1:=by apply Subtype.ext;simp [reverseI]
@[simp] lemma reverseI_one:reverseI 1=0:=by apply Subtype.ext;simp [reverseI]
@[simp] lemma reverseI_clos(t:J):reverseI (clos t)=clos (revJ t):=rfl

variable (H:I₀×J→ext E)(hH:Continuous H)(i j:ι)(l r:J)(hLR:(l:ℝ)<r)
def capLeft(z:I₀×I₀):ℂ:=shape E i l (H (z.1,l)) z.2
def capRight(z:I₀×I₀):ℂ:=shape E j (revJ r) (H (z.1,r)) (reverseI z.2)
def capMid(z:I₀×I₀):ℂ:=(H (z.1,clipped l r hLR z.2):ℂ)
def cap(z:I₀×I₀):ℂ:=if (z.2:ℝ)≤l then capLeft E H i l z else
  if (z.2:ℝ)≤r then capMid E H l r hLR z else capRight E H j r z

include hH in
lemma capLeft_cont:Continuous (capLeft E H i l):=
  (shape_cont E i l).comp ((hH.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
include hH in
lemma capRight_cont:Continuous (capRight E H j r):=
  (shape_cont E j (revJ r)).comp ((hH.comp (continuous_fst.prodMk continuous_const)).prodMk
    (reverseI_cont.comp continuous_snd))
include hH in
lemma capMid_cont:Continuous (capMid E H l r hLR):=continuous_subtype_val.comp
  (hH.comp (continuous_fst.prodMk ((clipped_cont l r hLR).comp continuous_snd)))

lemma capLeft_cut(s:I₀):capLeft E H i l (s,clos l)=(H (s,l):ℂ):=shape_cut E i l _
lemma capRight_cut(s:I₀):capRight E H j r (s,clos r)=(H (s,r):ℂ):=by
  change shape E j (revJ r) (H (s,r)) (reverseI (clos r))=(H (s,r):ℂ)
  rw [reverseI_clos]
  exact shape_cut E j (revJ r) _
lemma capMid_l(s:I₀):capMid E H l r hLR (s,clos l)=(H (s,l):ℂ):=by
  unfold capMid
  rw [clipped_clos l r hLR ⟨le_rfl,hLR.le⟩]
lemma capMid_r(s:I₀):capMid E H l r hLR (s,clos r)=(H (s,r):ℂ):=by
  unfold capMid
  rw [clipped_clos l r hLR ⟨hLR.le,le_rfl⟩]
include hH in
theorem cap_cont:Continuous (cap E H i j l r hLR):=by
  unfold cap
  refine Continuous.if_le (capLeft_cont E H hH i l)
    (Continuous.if_le (capMid_cont E H hH l r hLR) (capRight_cont E H hH j r)
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_)
    (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  · rintro ⟨s,t⟩ he
    have ht:t=clos r:=Subtype.ext he
    subst t
    exact (capMid_r E H l r hLR s).trans (capRight_cut E H j r s).symm
  · rintro ⟨s,t⟩ he
    have ht:t=clos l:=Subtype.ext he
    subst t
    rw [if_pos (show (clos l:ℝ)≤r from hLR.le)]
    exact (capLeft_cut E H i l s).trans (capMid_l E H l r hLR s).symm

theorem cap_ends(s:I₀):cap E H i j l r hLR (s,0)∈disk E i∧cap E H i j l r hLR (s,1)∈disk E j:=by
  constructor
  · unfold cap capLeft
    rw [if_pos (show ((0:I₀):ℝ)≤l from l.property.1.le)]
    exact shape_zero_mem E i l (H (s,l))
  · unfold cap capRight
    rw [if_neg (show ¬((1:I₀):ℝ)≤l from l.property.2.not_ge),
      if_neg (show ¬((1:I₀):ℝ)≤r from r.property.2.not_ge),reverseI_one]
    exact shape_zero_mem E j (revJ r) (H (s,r))

variable (B:ι→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (hL:∀s:I₀,(H (s,l):ℂ)∈broad E B i)(hR:∀s:I₀,(H (s,r):ℂ)∈broad E B j)
include hB hDis hL hR in
theorem cap_interior (s t:I₀)(h0:t≠0)(h1:t≠1):cap E H i j l r hLR (s,t)∈ext E:=by
  unfold cap
  by_cases hl:(t:ℝ)≤l
  · rw [if_pos hl]
    exact shape_inside E B hB hDis i l (H (s,l)) (hL s) hl
      (lt_of_le_of_ne t.property.1 (fun h=>h0 (Subtype.ext h.symm)))
  · rw [if_neg hl]
    by_cases hr:(t:ℝ)≤r
    · rw [if_pos hr];exact (H (s,clipped l r hLR t)).property
    · rw [if_neg hr]
      have hRev:(reverseI t:ℝ)≤revJ r:=by change 1-(t:ℝ)≤1-(r:ℝ);linarith
      exact shape_inside E B hB hDis j (revJ r) (H (s,r)) (hR s) hRev
        (sub_pos.2 (lt_of_le_of_ne t.property.2 (fun h=>h1 (Subtype.ext h))))
end GeneralMultibrot.ActualPrimitiveCompactCapFamily
#print axioms GeneralMultibrot.ActualPrimitiveCompactCapFamily.cap_cont
#print axioms GeneralMultibrot.ActualPrimitiveCompactCapFamily.cap_ends
#print axioms GeneralMultibrot.ActualPrimitiveCompactCapFamily.cap_interior
