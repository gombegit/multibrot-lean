/-
Actual compact proper-homotopy from a landed compact path to its
fixed-cut radial cap. This preserves the original physical marked
low disks and fixes the retained middle pointwise.
-/
module
public import GeneralMultibrot.ActualPrimitiveClosedTailRecovery
public import GeneralMultibrot.ActualPrimitiveCompactCapFamily
public import Mathlib.Topology.Homotopy.Basic
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveClosedTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactCapFamily
namespace GeneralMultibrot.ActualPrimitiveClosedCompactDeform
set_option maxHeartbeats 3500000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)
def CompactProper (γ:C(I₀,ℂ)):Prop:=γ 0∈(⋃i,disk E i) ∧γ 1∈(⋃i,disk E i)∧
  ∀t:I₀,t≠0→t≠1→γ t∈ext E
def CompactHom (γ η:C(I₀,ℂ)):Prop:=ContinuousMap.HomotopicWith γ η (CompactProper E)
theorem compactHom_iff {γ η:C(I₀,ℂ)}:
    CompactHom E γ η↔∃H:C(I₀×I₀,ℂ),(∀t,H (0,t)=γ t)∧(∀t,H (1,t)=η t)∧
      ∀s,CompactProper E (H.curry s):=by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap,H.map_zero_left,H.map_one_left,H.prop'⟩
  · rintro ⟨H,h0,h1,hProp⟩
    exact ⟨⟨⟨H,h0,h1⟩,hProp⟩⟩

variable (γ:C(I₀,ℂ))(i j:ι)(l r:J)(hLR:(l:ℝ)<r)
variable (h0:‖(E i).symm (γ 0)‖=1)(h1:‖(E j).symm (γ 1)‖=1)
variable (hInt:∀t:I₀,t≠0→t≠1→γ t∈ext E)
def opened(t:J):ext E:=⟨γ (clos t),hInt _ (fun h=>t.property.1.ne' (congrArg Subtype.val h))
  (fun h=>t.property.2.ne (congrArg Subtype.val h))⟩

def ql(t:I₀):ℂ:=(E i).symm (γ t)
def qr(t:I₀):ℂ:=(E j).symm (γ (reverseI t))
def rhoL:ℝ:=‖ql E γ i (clos l)‖
def rhoR:ℝ:=‖qr E γ j (clos (revJ r))‖

lemma ql_cont:Continuous (ql E γ i):=(E i).symm.continuous.comp γ.continuous
lemma qr_cont:Continuous (qr E γ j):=(E j).symm.continuous.comp (γ.continuous.comp reverseI_cont)
include hInt in
lemma rhoL_pos:1<rhoL E γ i l:=norm_ext E (opened E γ hInt l) i
include hInt in
lemma rhoR_pos:1<rhoR E γ j r:=by
  have h:=norm_ext E (opened E γ hInt r) j
  change 1<‖(E j).symm (γ (clos r))‖ at h
  simpa [rhoR,qr] using h
include h0 hInt in
lemma ql_nonzero(t:I₀)(ht:(t:ℝ)≤l):ql E γ i t≠0:=by
  by_cases h:t=0
  · subst t
    intro he
    have hh:=h0
    change (E i).symm (γ 0)=0 at he
    rw [he,norm_zero] at hh
    norm_num at hh
  have hNe:t≠1:=fun he=>by subst t;exact l.property.2.not_ge ht
  have hh:=norm_ext E ⟨γ t,hInt t h hNe⟩ i
  intro he
  change ‖ql E γ i t‖>1 at hh
  rw [he,norm_zero] at hh
  norm_num at hh
include h1 hInt in
lemma qr_nonzero(t:I₀)(ht:(t:ℝ)≤revJ r):qr E γ j t≠0:=by
  by_cases h:t=0
  · subst t
    intro he
    have hh:=h1
    change (E j).symm (γ (reverseI 0))=0 at he
    rw [reverseI_zero] at he
    rw [he,norm_zero] at hh
    norm_num at hh
  have hNe:t≠1:=fun he=>by subst t;exact (revJ r).property.2.not_ge ht
  have hRev:reverseI (reverseI t)=t:=by apply Subtype.ext;simp [reverseI]
  have hN0:reverseI t≠0:=fun he=>hNe (by simpa [hRev] using congrArg reverseI he)
  have hN1:reverseI t≠1:=fun he=>h (by simpa [hRev] using congrArg reverseI he)
  have hh:=norm_ext E ⟨γ (reverseI t),hInt _ hN0 hN1⟩ j
  intro he
  change ‖qr E γ j t‖>1 at hh
  rw [he,norm_zero] at hh
  norm_num at hh

def L(z:I₀×I₀):ℂ:=E i (closedTail l (ql E γ i) (rhoL E γ i l) z.1 z.2)
def R(z:I₀×I₀):ℂ:=E j (closedTail (revJ r) (qr E γ j) (rhoR E γ j r) z.1 (reverseI z.2))
def H(z:I₀×I₀):ℂ:=if (z.2:ℝ)≤l then L E γ i l z else
  if (z.2:ℝ)≤r then γ z.2 else R E γ j r z
include h0 hInt in
lemma Lcont:Continuous (L E γ i l):=(E i).continuous.comp
  (closedTail_cont l (ql E γ i) (rhoL E γ i l) (ql_cont E γ i) (ql_nonzero E γ i l h0 hInt))
include h1 hInt in
lemma Rcont:Continuous (R E γ j r):=(E j).continuous.comp
  ((closedTail_cont (revJ r) (qr E γ j) (rhoR E γ j r) (qr_cont E γ j) (qr_nonzero E γ j r h1 hInt)).comp
    (continuous_fst.prodMk (reverseI_cont.comp continuous_snd)))
include hInt in
lemma Lcut(s:I₀):L E γ i l (s,clos l)=γ (clos l):=by
  unfold L
  change E i (closedTail l (ql E γ i) (rhoL E γ i l) s (cutTime l))=_
  have hh:=closedTail_cut l (ql E γ i) (rhoL E γ i l) s (show ‖ql E γ i (cutTime l)‖=rhoL E γ i l from rfl) (zero_lt_one.trans (rhoL_pos E γ i l hInt))
  exact (congrArg (E i) hh).trans ((E i).apply_symm_apply _)
include hInt in
lemma Rcut(s:I₀):R E γ j r (s,clos r)=γ (clos r):=by
  unfold R
  rw [reverseI_clos]
  change E j (closedTail (revJ r) (qr E γ j) (rhoR E γ j r) s (cutTime (revJ r)))=_
  have hh:=closedTail_cut (revJ r) (qr E γ j) (rhoR E γ j r) s (show ‖qr E γ j (cutTime (revJ r))‖=rhoR E γ j r from rfl) (zero_lt_one.trans (rhoR_pos E γ j r hInt))
  rw [hh]
  have hc:cutTime (revJ r)=clos (revJ r):=rfl
  rw [hc]
  simp [qr]
include hLR h0 h1 hInt in
lemma Hcont:Continuous (H E γ i j l r):=by
  unfold H
  refine Continuous.if_le (Lcont E γ i l h0 hInt)
    (Continuous.if_le (γ.continuous.comp continuous_snd) (Rcont E γ j r h1 hInt)
       (continuous_subtype_val.comp continuous_snd) continuous_const ?_)
    (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  · rintro ⟨s,t⟩ he
    have ht:t=clos r:=Subtype.ext he
    subst t
    exact (Rcut E γ j r hInt s).symm
  · rintro ⟨s,t⟩ he
    have ht:t=clos l:=Subtype.ext he
    subst t
    rw [if_pos (show (clos l:ℝ)≤r from hLR.le)]
    exact Lcut E γ i l hInt s

include h0 h1 hInt in
theorem Hzero(t:I₀):H E γ i j l r (0,t)=γ t:=by
  unfold H
  by_cases ht:(t:ℝ)≤l
  · rw [if_pos ht]
    change E i (closedTail l (ql E γ i) (rhoL E γ i l) 0 t)=_
    rw [closedTail_zero _ _ _ ht (ql_nonzero E γ i l h0 hInt t ht)]
    exact (E i).apply_symm_apply _
  · rw [if_neg ht]
    by_cases hr:(t:ℝ)≤r
    · rw [if_pos hr]
    · rw [if_neg hr]
      have hRev:(reverseI t:ℝ)≤revJ r:=by change 1-(t:ℝ)≤1-(r:ℝ);linarith
      change E j (closedTail (revJ r) (qr E γ j) (rhoR E γ j r) 0 (reverseI t))=_
      rw [closedTail_zero _ _ _ hRev (qr_nonzero E γ j r h1 hInt _ hRev)]
      have hRev2:reverseI (reverseI t)=t:=by apply Subtype.ext;simp [reverseI]
      simp [qr,hRev2]

include hInt in
theorem Hone(t:I₀):H E γ i j l r (1,t)=cap E (fun z=>opened E γ hInt z.2) i j l r hLR (1,t):=by
  unfold H cap
  by_cases ht:(t:ℝ)≤l
  · rw [if_pos ht,if_pos ht]
    change E i (closedTail l (ql E γ i) (rhoL E γ i l) 1 t)=_
    rw [closedTail_one _ _ _ ht]
    rfl
  · rw [if_neg ht,if_neg ht]
    by_cases hr:(t:ℝ)≤r
    · rw [if_pos hr,if_pos hr]
      have hc:clos (clipped l r hLR t)=t:=Subtype.ext (clipped_eq l r hLR ⟨(lt_of_not_ge ht).le,hr⟩)
      change γ t=γ (clos (clipped l r hLR t))
      rw [hc]
    · rw [if_neg hr,if_neg hr]
      have hRev:(reverseI t:ℝ)≤revJ r:=by change 1-(t:ℝ)≤1-(r:ℝ);linarith
      change E j (closedTail (revJ r) (qr E γ j) (rhoR E γ j r) 1 (reverseI t))=_
      rw [closedTail_one _ _ _ hRev]
      have hRev2:reverseI (clos (revJ r))=clos r:=by rw [reverseI_clos,revJ_revJ]
      rw [show cutTime (revJ r)=clos (revJ r) from rfl]
      simp [rhoR,qr,capRight,shape,shapeR,coord,opened,hRev2]

variable (B:ι→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (hLb:∀t:I₀,(t:ℝ)≤l→γ t∈broad E B i)
variable (hRb:∀t:I₀,(r:ℝ)≤t→γ t∈broad E B j)
include h0 h1 hInt hB hDis hLb hRb in
theorem Hproper(s:I₀):
    (H E γ i j l r (s,0)∈disk E i∧H E γ i j l r (s,1)∈disk E j)∧
      ∀t:I₀,t≠0→t≠1→H E γ i j l r (s,t)∈ext E:=by
  constructor
  · constructor
    · unfold H
      rw [if_pos (show ((0:I₀):ℝ)≤l from l.property.1.le)]
      apply (mem_disk_iff E i _).2
      unfold L
      rw [(E i).symm_apply_apply,closedTail_endpoint l (ql E γ i) (rhoL E γ i l) s h0 (ql_nonzero E γ i l h0 hInt)]
    · unfold H
      rw [if_neg (show ¬((1:I₀):ℝ)≤l from l.property.2.not_ge),if_neg (show ¬((1:I₀):ℝ)≤r from r.property.2.not_ge)]
      apply (mem_disk_iff E j _).2
      unfold R
      rw [(E j).symm_apply_apply,reverseI_one]
      have hh:‖qr E γ j 0‖=1:=by simpa [qr] using h1
      rw [closedTail_endpoint (revJ r) (qr E γ j) (rhoR E γ j r) s hh (qr_nonzero E γ j r h1 hInt)]
  · intro t ht0 ht1
    unfold H
    by_cases ht:(t:ℝ)≤l
    · rw [if_pos ht]
      let x:ext E:=⟨γ t,hInt _ ht0 ht1⟩
      have hQ:=norm_ext E x i
      have hR:rhoL E γ i l≤B i:=(mem_broad_iff E B i _).1 (hLb (clos l) le_rfl)
      have hBt:‖ql E γ i t‖≤B i:=(mem_broad_iff E B i _).1 (hLb t ht)
      have hS:=closedTail_strict l (ql E γ i) (rhoL E γ i l) (rhoL_pos E γ i l hInt)
        (s:=s) ht (lt_of_le_of_ne t.property.1 (fun he=>ht0 (Subtype.ext he.symm))) hQ (ql_nonzero E γ i l h0 hInt)
      have hW:=closedTail_bounds l (ql E γ i) (rhoL E γ i l) (rhoL_pos E γ i l hInt) hR
        (s:=s) ht hQ.le hBt (ql_nonzero E γ i l h0 hInt)
      exact exterior_of_annulus E B hB hDis i hS hW.2
    · rw [if_neg ht]
      by_cases hr:(t:ℝ)≤r
      · rw [if_pos hr];exact hInt _ ht0 ht1
      · rw [if_neg hr]
        have hRev:(reverseI t:ℝ)≤revJ r:=by change 1-(t:ℝ)≤1-(r:ℝ);linarith
        have hRev2:reverseI (reverseI t)=t:=by apply Subtype.ext;simp [reverseI]
        have hQ:1<‖qr E γ j (reverseI t)‖:=by simpa [qr,hRev2] using norm_ext E ⟨γ t,hInt t ht0 ht1⟩ j
        have hBq:‖qr E γ j (reverseI t)‖≤B j:=by simpa [qr,hRev2] using (mem_broad_iff E B j _).1 (hRb t (le_of_not_ge hr))
        have hqR:rhoR E γ j r≤B j:=by
          have he:reverseI (clos (revJ r))=clos r:=by rw [reverseI_clos,revJ_revJ]
          simpa [rhoR,qr,he] using (mem_broad_iff E B j _).1 (hRb (clos r) le_rfl)
        have hS:=closedTail_strict (revJ r) (qr E γ j) (rhoR E γ j r) (rhoR_pos E γ j r hInt)
          (s:=s) hRev (sub_pos.2 (lt_of_le_of_ne t.property.2 (fun he=>ht1 (Subtype.ext he))))
          hQ (qr_nonzero E γ j r h1 hInt)
        have hW:=closedTail_bounds (revJ r) (qr E γ j) (rhoR E γ j r) (rhoR_pos E γ j r hInt) hqR
          (s:=s) hRev hQ.le hBq (qr_nonzero E γ j r h1 hInt)
        exact exterior_of_annulus E B hB hDis j hS hW.2

include h0 h1 hInt hB hDis hLb hRb in
theorem actual_closed_deform:
    ∃K:C(I₀×I₀,ℂ),(∀t,K (0,t)=γ t)∧
      (∀t,K (1,t)=cap E (fun z=>opened E γ hInt z.2) i j l r hLR (1,t))∧
      ∀s,CompactProper E (K.curry s):=by
  let K:C(I₀×I₀,ℂ):=⟨H E γ i j l r,Hcont E γ i j l r hLR h0 h1 hInt⟩
  refine ⟨K,Hzero E γ i j l r h0 h1 hInt,Hone E γ i j l r hLR hInt,fun s=>?_⟩
  obtain ⟨hE,hM⟩:=Hproper E γ i j l r h0 h1 hInt B hB hDis hLb hRb s
  exact ⟨mem_iUnion.2 ⟨i,hE.1⟩,mem_iUnion.2 ⟨j,hE.2⟩,hM⟩
end GeneralMultibrot.ActualPrimitiveClosedCompactDeform
#print axioms GeneralMultibrot.ActualPrimitiveClosedCompactDeform.actual_closed_deform
