/-
Reconstructed source after executor reset. True two-end annular
homotopy of the same physical center-exterior path, with the retained
middle fixed pointwise. Compactness is checked on the whole parameter
square, not separately in each slice. No LC/landing assumption.
-/
module
public import GeneralMultibrot.ActualPrimitiveRadialTailRecovery
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.ContinuousMap.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
namespace GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
set_option maxHeartbeats 2800000
variable {ι:Type*}
def disk (E:ι→ℂ≃ₜℂ)(i:ι):Set ℂ:=E i ''closedBall 0 1
def ext (E:ι→ℂ≃ₜℂ):Set ℂ:=(⋃i,disk E i)ᶜ
def broad (E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(i:ι):Set ℂ:=E i ''closedBall 0 (B i)

lemma mem_disk_iff (E:ι→ℂ≃ₜℂ)(i:ι)(z:ℂ):z∈disk E i↔‖(E i).symm z‖≤1:=by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [mem_closedBall,dist_zero_right] using hx
  · intro hz
    exact ⟨(E i).symm z,by simpa [mem_closedBall,dist_zero_right] using hz,Homeomorph.apply_symm_apply _ _⟩

lemma mem_broad_iff (E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(i:ι)(z:ℂ):z∈broad E B i↔‖(E i).symm z‖≤B i:=by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [mem_closedBall,dist_zero_right] using hx
  · intro hz
    exact ⟨(E i).symm z,by simpa [mem_closedBall,dist_zero_right] using hz,Homeomorph.apply_symm_apply _ _⟩

lemma norm_ext (E:ι→ℂ≃ₜℂ)(z:ext E)(i:ι):1<‖(E i).symm (z:ℂ)‖:=by
  exact lt_of_not_ge (fun h=>z.property (mem_iUnion.2 ⟨i,(mem_disk_iff E i _).2 h⟩))

lemma exterior_of_annulus (E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(hB:∀i,1<B i)
    (hDis:Pairwise (Disjoint on broad E B)) (i:ι){z:ℂ}(h₁:1<‖z‖)(h₂:‖z‖≤B i):E i z∈ext E:=by
  intro h
  obtain ⟨j,hj⟩:=mem_iUnion.1 h
  by_cases hji:j=i
  · have hh:‖(E i).symm (E i z)‖≤1:=(mem_disk_iff E i _).1 (hji ▸ hj)
    exact h₁.not_ge (by simpa using hh)
  · exact disjoint_left.1 (hDis hji)
      ((mem_broad_iff E B j _).2 (((mem_disk_iff E j _).1 hj).trans (hB j).le))
      ((mem_broad_iff E B i _).2 (by simpa using h₂))

def revJ(t:J):J:=⟨1-(t:ℝ),sub_pos.2 t.property.2,sub_lt_self _ t.property.1⟩
lemma revJ_cont:Continuous revJ:=by
  apply Continuous.subtype_mk
  fun_prop
@[simp] lemma revJ_revJ (t:J):revJ (revJ t)=t:=by apply Subtype.ext;simp [revJ]
lemma revJ_inj:Injective revJ:=fun x y h=>by
  simpa using congrArg revJ h

/-- Uniform escape of every compact subset under a whole physical
homotopy yields actual properness on I×J. -/
theorem actual_uniform_proper {Y:Type*}[TopologicalSpace Y][T2Space Y][CompactlyCoherentSpace Y]
    (g:I₀×J→Y)(hg:Continuous g)
    (hTail:∀C:Set Y,IsCompact C→∃ε>0,∀s:I₀,∀t:J,
      ((t:ℝ)<ε∨1-ε<(t:ℝ))→g (s,t)∉C):IsProperMap g:=by
  refine isProperMap_iff_isCompact_preimage.2 ⟨hg,?_⟩
  intro C hC
  obtain ⟨a,ha,hA⟩:=hTail C hC
  let ε:=min a (1/4)
  have hε:0<ε:=lt_min ha (by norm_num)
  let W:Set J:=Subtype.val ⁻¹' Icc ε (1-ε)
  have hW:IsCompact W:=by
    rw [Subtype.isCompact_iff]
    have he:Subtype.val '' W=Icc ε (1-ε):=by
      ext x
      constructor
      · rintro ⟨t,ht,rfl⟩;exact ht
      · intro hx
        exact ⟨⟨x,hε.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hε)⟩,hx,rfl⟩
    rw [he]
    exact isCompact_Icc
  apply (isCompact_univ.prod hW).of_isClosed_subset (hC.isClosed.preimage hg)
  intro z hz
  refine ⟨trivial,?_,?_⟩
  · by_contra! hn
    exact hA z.1 z.2 (Or.inl (hn.trans_le (min_le_left _ _))) hz
  · by_contra! hn
    exact hA z.1 z.2 (Or.inr (by linarith [min_le_left a (1/4)])) hz

variable (E:ι→ℂ≃ₜℂ)(B ρ:ι→ℝ)
variable (hB:∀i,1<B i)(hρ:∀i,1<ρ i∧ρ i≤B i)
variable (hDis:Pairwise (Disjoint on broad E B))
variable (β:J→ext E)(hβ:Continuous β)
variable (i j:ι)(l r:J)(hLR:(l:ℝ)<r)
variable (hL:∀t:J,(t:ℝ)≤l→(β t:ℂ)∈broad E B i)
variable (hR:∀t:J,(r:ℝ)≤t→(β t:ℂ)∈broad E B j)
variable (hl:‖(E i).symm (β l:ℂ)‖=ρ i)(hr:‖(E j).symm (β r:ℂ)‖=ρ j)

def qL(t:J):ℂ:=(E i).symm (β t:ℂ)
def qR(t:J):ℂ:=(E j).symm (β (revJ t):ℂ)
include hβ in
lemma qL_cont:Continuous (qL E β i):=(E i).symm.continuous.comp (continuous_subtype_val.comp hβ)
include hβ in
lemma qR_cont:Continuous (qR E β j):=(E j).symm.continuous.comp ((continuous_subtype_val.comp hβ).comp revJ_cont)
lemma qL_ne(t:J):qL E β i t≠0:=fun h=>by
  have hh:=norm_ext E (β t) i
  rw [←show qL E β i t=(E i).symm (β t:ℂ) from rfl,h,norm_zero] at hh
  norm_num at hh
lemma qR_ne(t:J):qR E β j t≠0:=qL_ne E β j (revJ t)

def left (z:I₀×J):ℂ:=E i (radialTail l (qL E β i) (ρ i) z.1 z.2)
def right (z:I₀×J):ℂ:=E j (radialTail (revJ r) (qR E β j) (ρ j) z.1 (revJ z.2))
include hβ in
lemma left_cont:Continuous (left E ρ β i l):=(E i).continuous.comp
  (radialTail_cont l (qL E β i) (ρ i) (qL_cont E β hβ i) fun t _=>qL_ne E β i t)
include hβ in
lemma right_cont:Continuous (right E ρ β j r):=(E j).continuous.comp
  ((radialTail_cont (revJ r) (qR E β j) (ρ j) (qR_cont E β hβ j) fun t _=>qR_ne E β j t).comp
    (continuous_fst.prodMk (revJ_cont.comp continuous_snd)))
include hρ hl in
lemma left_fixed (s:I₀):left E ρ β i l (s,l)=(β l:ℂ):=by
  unfold left
  rw [radialTail_cut l (qL E β i) (ρ i) s hl (zero_lt_one.trans (hρ i).1)]
  exact (E i).apply_symm_apply _
include hρ hr in
lemma right_fixed (s:I₀):right E ρ β j r (s,r)=(β r:ℂ):=by
  unfold right
  have h:‖qR E β j (revJ r)‖=ρ j:=by simpa [qR] using hr
  rw [radialTail_cut _ _ _ _ h (zero_lt_one.trans (hρ j).1)]
  simp [qR]

def hom (z:I₀×J):ℂ:=
  if (z.2:ℝ)≤l then left E ρ β i l z else
    if (z.2:ℝ)≤r then (β z.2:ℂ) else right E ρ β j r z

include hβ hLR hρ hl hr in
lemma hom_cont:Continuous (hom E ρ β i j l r):=by
  unfold hom
  refine Continuous.if_le (left_cont E ρ β hβ i l)
    (Continuous.if_le (continuous_subtype_val.comp (hβ.comp continuous_snd))
      (right_cont E ρ β hβ j r) (continuous_subtype_val.comp continuous_snd)
      continuous_const ?_) (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  · rintro ⟨s,t⟩ he
    have ht:t=r:=Subtype.ext he
    subst t
    exact (right_fixed E B ρ hρ β j r hr s).symm
  · rintro ⟨s,t⟩ he
    have ht:t=l:=Subtype.ext he
    subst t
    rw [if_pos hLR.le]
    exact left_fixed E B ρ hρ β i l hl s

include hρ hL hR hB hDis in
lemma hom_mem(z:I₀×J):hom E ρ β i j l r z∈ext E:=by
  unfold hom
  split
  next h =>
    have hNorm:=radialTail_bounds l (qL E β i) (ρ i) (hρ i).1 (hρ i).2 (s:=z.1) h
      (norm_ext E (β z.2) i) ((mem_broad_iff E B i _).1 (hL z.2 h))
      (fun t _=>qL_ne E β i t)
    exact exterior_of_annulus E B hB hDis i hNorm.1 hNorm.2
  next h =>
    split
    next _=>exact (β z.2).property
    next h' =>
      have hRev:(revJ z.2:ℝ)≤revJ r:=by change 1-(z.2:ℝ)≤1-(r:ℝ);linarith
      have hR':(r:ℝ)≤z.2:=le_of_not_ge h'
      have hQ:1<‖qR E β j (revJ z.2)‖:=by simpa [qR] using norm_ext E (β z.2) j
      have hBq:‖qR E β j (revJ z.2)‖≤B j:=by simpa [qR] using (mem_broad_iff E B j _).1 (hR z.2 hR')
      have hNorm:=radialTail_bounds (revJ r) (qR E β j) (ρ j) (hρ j).1 (hρ j).2 (s:=z.1) hRev hQ hBq
        (fun t _=>qR_ne E β j t)
      exact exterior_of_annulus E B hB hDis j hNorm.1 hNorm.2

def homSub(z:I₀×J):ext E:=⟨hom E ρ β i j l r z,hom_mem E B ρ hB hρ hDis β i j l r hL hR z⟩

lemma hom_zero(t:J):hom E ρ β i j l r (0,t)=(β t:ℂ):=by
  unfold hom
  split
  next h =>
    unfold left
    rw [radialTail_zero l (qL E β i) (ρ i) h (qL_ne E β i t)]
    exact (E i).apply_symm_apply _
  next h =>
    split
    next _=>rfl
    next h'=>
      unfold right
      have hRev:(revJ t:ℝ)≤revJ r:=by change 1-(t:ℝ)≤1-(r:ℝ);linarith
      rw [radialTail_zero _ _ _ hRev (qR_ne E β j _)]
      simp [qR]

include hρ hl in
lemma hom_middle {t:J}(ht:(l:ℝ)≤t∧(t:ℝ)≤r)(s:I₀):
    hom E ρ β i j l r (s,t)=(β t:ℂ):=by
  unfold hom
  by_cases h:(t:ℝ)≤l
  · have ht':t=l:=Subtype.ext (le_antisymm h ht.1)
    subst t
    rw [if_pos le_rfl]
    exact left_fixed E B ρ hρ β i l hl s
  · rw [if_neg h,if_pos ht.2]

variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε)
variable (hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<1+ε)

lemma compact_gap (C:Set (ext E))(hC:IsCompact C)(k:ι):
    ∃a>0,∀z∈C,1+a≤‖(E k).symm (z:ℂ)‖:=by
  rcases eq_empty_or_nonempty C with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  · let f:ext E→ℝ:=fun z=>‖(E k).symm (z:ℂ)‖
    have hf:Continuous f:=((E k).symm.continuous.comp continuous_subtype_val).norm
    obtain ⟨z,hz,hmin⟩:=hC.exists_isMinOn h hf.continuousOn
    have hp:1<f z:=norm_ext E z k
    refine ⟨f z-1,sub_pos.2 hp,fun w hw=>?_⟩
    have hh:=hmin hw
    dsimp [f] at hh ⊢
    linarith

include hβ hLR hL hR hl hr hLow hHigh hB hρ hDis in
theorem actual_splice_hom_proper:IsProperMap (homSub E B ρ hB hρ hDis β i j l r hL hR):=by
  let F:=homSub E B ρ hB hρ hDis β i j l r hL hR
  have hFc:Continuous F:=(hom_cont E B ρ hρ β hβ i j l r hLR hl hr).subtype_mk _
  apply actual_uniform_proper F hFc
  intro C hC
  obtain ⟨a,ha,hA⟩:=compact_gap E C hC i
  obtain ⟨b,hb,hB'⟩:=compact_gap E C hC j
  obtain ⟨δ,hδ,hD⟩:=radialTail_uniform l (qL E β i) (ρ i) ha (hρ i).1
    (fun t _=>norm_ext E (β t) i) (hLow a ha)
  obtain ⟨η,hη,hE⟩:=radialTail_uniform (revJ r) (qR E β j) (ρ j) hb (hρ j).1
    (fun t _=>norm_ext E (β (revJ t)) j) (hHigh b hb)
  let ε:=min (min δ η) (min (l:ℝ) (1-(r:ℝ)))
  have he:0<ε:=lt_min (lt_min hδ hη) (lt_min l.property.1 (sub_pos.2 r.property.2))
  refine ⟨ε,he,?_⟩
  intro s t ht hC'
  rcases ht with ht|ht
  · have htL:(t:ℝ)≤l:=ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ha':(t:ℝ)<δ:=ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh:=hD s t ha'
    have hh':1+a≤‖(E i).symm (F (s,t):ℂ)‖:=hA _ hC'
    change 1+a≤‖(E i).symm (hom E ρ β i j l r (s,t))‖ at hh'
    rw [hom,if_pos htL] at hh'
    exact hh.2.not_ge (by simpa [left] using hh')
  · have htR:(r:ℝ)<t:=by have he':ε≤1-(r:ℝ):=(min_le_right _ _).trans (min_le_right _ _);linarith
    have htL':¬(t:ℝ)≤l:=not_le.2 (hLR.trans htR)
    have hq:(revJ t:ℝ)<η:=by
      have he':ε≤η:=(min_le_left _ _).trans (min_le_right _ _)
      change 1-(t:ℝ)<η
      linarith
    have hh:=hE s (revJ t) hq
    have hh':1+b≤‖(E j).symm (F (s,t):ℂ)‖:=hB' _ hC'
    change 1+b≤‖(E j).symm (hom E ρ β i j l r (s,t))‖ at hh'
    rw [hom,if_neg htL',if_neg (not_le.2 htR)] at hh'
    exact hh.2.not_ge (by simpa [right] using hh')

end GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
#print axioms GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.actual_uniform_proper
#print axioms GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.hom_mem
#print axioms GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.hom_cont
#print axioms GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.hom_middle
#print axioms GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.actual_splice_hom_proper
