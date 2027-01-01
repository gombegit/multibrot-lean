/- Relative homotopy for a genuine local compact collapse.
Push outward along the true positive collar, then inward along the
ordinary disk radius. It never passes through the chosen collapsed
point. This is the actual topological input for finite marked lifts.
Restored proof draft; not kernel-checked after recovery. -/
module
public import GeneralMultibrot.ActualPrimitiveLocalCollapseMap
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.ActualPrimitiveLocalCollapse
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveLocalCollapseHomotopy
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4500000
variable {U K:Set ℂ}(C:Data U K)
local notation "I" => ↥(Icc (0:ℝ) 1)
local notation "H" => ↥(Ioc (0:ℝ) 1)
local notation "Z" => ↥(closure U\K)
local notation "B" => ↥(frontier U)

def radUp(t:↥(Icc (0:ℝ) (1/2)))(r:H):H:=
  ⟨(1-2*(t:ℝ))*(r:ℝ)+2*(t:ℝ),by
    have h0:=t.2.1
    have h1:=t.2.2
    have hr:=r.2.1
    by_cases he:(t:ℝ)=0
    · simpa[he] using hr
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hr.le) (by positivity)
  ,by
    have hB:0≤1-2*(t:ℝ):=by linarith[t.2.2]
    nlinarith [mul_le_mul_of_nonneg_left r.2.2 hB]⟩

def radDown(t:↥(Icc (1/2:ℝ) 1))(r:H):H:=
  ⟨(2*(t:ℝ)-1)*(r:ℝ)+(2-2*(t:ℝ)),by
    have h0:0≤2*(t:ℝ)-1:=by linarith[t.2.1]
    have h1:0≤2-2*(t:ℝ):=by linarith[t.2.2]
    have hr:=r.2.1
    by_cases he:(t:ℝ)=1
    · simpa[he] using hr
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 hr.le) (by have:=t.2.2;linarith [lt_of_le_of_ne this he])
  ,by
    have hB:0≤2*(t:ℝ)-1:=by linarith[t.2.1]
    nlinarith [mul_le_mul_of_nonneg_left r.2.2 hB]⟩

end GeneralMultibrot.ActualPrimitiveLocalCollapseHomotopy

open GeneralMultibrot.ActualPrimitiveLocalCollapseHomotopy
namespace GeneralMultibrot.ActualPrimitiveLocalCollapse.Data
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
variable {U K:Set ℂ}(C:Data U K)
local notation "I" => ↥(Icc (0:ℝ) 1)
local notation "H" => ↥(Ioc (0:ℝ) 1)
local notation "Z" => ↥(closure U\K)
local notation "B" => ↥(frontier U)

def up(t:↥(Icc (0:ℝ) (1/2)))(z:Z):ℂ:=
  C.collar (radUp t (C.collar.symm z).1,(C.collar.symm z).2)

def down(t:↥(Icc (1/2:ℝ) 1))(z:Z):ℂ:=
  C.round (radDown t (C.collar.symm z).1) (C.collar.symm z).2

theorem up_cont:Continuous (fun q:↥(Icc (0:ℝ) (1/2))×Z=>C.up q.1 q.2):=by
  unfold up radUp
  apply continuous_subtype_val.comp
  apply C.collar.continuous.comp
  exact (by fun_prop : Continuous (fun q:↥(Icc (0:ℝ) (1/2))×Z=>
    (1-2*(q.1:ℝ))*((C.collar.symm q.2).1:ℝ)+2*(q.1:ℝ))).subtype_mk _ |>.prodMk
      (continuous_snd.comp (C.collar.symm.continuous.comp continuous_snd))

theorem down_cont:Continuous (fun q:↥(Icc (1/2:ℝ) 1)×Z=>C.down q.1 q.2):=by
  unfold down Data.round radDown
  apply C.β.continuous.comp
  exact (Complex.continuous_ofReal.comp (by fun_prop :
    Continuous (fun q:↥(Icc (1/2:ℝ) 1)×Z=>
    (2*(q.1:ℝ)-1)*((C.collar.symm q.2).1:ℝ)+(2-2*(q.1:ℝ))))).mul
    (C.β.symm.continuous.comp (continuous_subtype_val.comp
    (continuous_snd.comp (C.collar.symm.continuous.comp continuous_snd))))

theorem up_half(z:Z):C.up ⟨1/2,by norm_num,le_rfl⟩ z=(C.collar.symm z).2:=by
  unfold up
  have h:radUp ⟨1/2,by norm_num,le_rfl⟩ (C.collar.symm z).1=⟨1,one_pos,le_rfl⟩:=by
    apply Subtype.ext;unfold radUp;norm_num
  rw[h,C.outer]

theorem down_half(z:Z):C.down ⟨1/2,le_rfl,by norm_num⟩ z=(C.collar.symm z).2:=by
  unfold down
  have h:radDown ⟨1/2,le_rfl,by norm_num⟩ (C.collar.symm z).1=⟨1,one_pos,le_rfl⟩:=by
    apply Subtype.ext;unfold radDown;norm_num
  rw[h];exact C.round_outer _

def localH(t:I)(z:Z):ℂ:=
  if h:(t:ℝ)≤1/2 then C.up ⟨t,t.2.1,h⟩ z
  else C.down ⟨t,le_of_lt (lt_of_not_ge h),t.2.2⟩ z

theorem local_cont:Continuous (fun q:I×Z=>C.localH q.1 q.2):=by
  let A:Set (I×Z):={q|(q.1:ℝ)≤1/2}
  let B':Set (I×Z):={q|1/2≤(q.1:ℝ)}
  have ha:IsClosed A:=isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hb:IsClosed B':=isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have hAll:A∪B'=univ:=by ext q;exact iff_true_intro (le_total (q.1:ℝ) (1/2))
  have hA:ContinuousOn (fun q:I×Z=>C.localH q.1 q.2) A:=by
    rw[continuousOn_iff_continuous_restrict]
    let f:A→↥(Icc (0:ℝ) (1/2))×Z:=fun q=>(⟨q.val.1,q.val.1.2.1,q.2⟩,q.val.2)
    have hf:Continuous f:=((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)
    apply (C.up_cont.comp hf).congr
    intro q
    change C.up ⟨q.val.1,q.val.1.2.1,q.2⟩ q.val.2=C.localH q.val.1 q.val.2
    rw[localH,dif_pos (show (q.val.1:ℝ)≤1/2 from q.2)]
  have hB:ContinuousOn (fun q:I×Z=>C.localH q.1 q.2) B':=by
    rw[continuousOn_iff_continuous_restrict]
    let f:B'→↥(Icc (1/2:ℝ) 1)×Z:=fun q=>(⟨q.val.1,q.2,q.val.1.2.2⟩,q.val.2)
    have hf:Continuous f:=((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)
    apply (C.down_cont.comp hf).congr
    intro q
    by_cases h:(q.val.1:ℝ)≤1/2
    · have he:(q.val.1:ℝ)=1/2:=h.antisymm q.2
      change C.down ⟨q.val.1,q.2,q.val.1.2.2⟩ q.val.2=C.localH q.val.1 q.val.2
      rw[localH,dif_pos h]
      have E1: (⟨q.val.1,q.2,q.val.1.2.2⟩:↥(Icc (1/2:ℝ) 1))=⟨1/2,le_rfl,by norm_num⟩:=Subtype.ext he
      have E2: (⟨q.val.1,q.val.1.2.1,h⟩:↥(Icc (0:ℝ) (1/2)))=⟨1/2,by norm_num,le_rfl⟩:=Subtype.ext he
      rw[E1,E2,C.down_half,C.up_half]
    · change C.down ⟨q.val.1,q.2,q.val.1.2.2⟩ q.val.2=C.localH q.val.1 q.val.2
      rw[localH,dif_neg h]
  exact continuousOn_univ.1 (hAll▸(continuousOn_union_iff_of_isClosed ha hb).2 ⟨hA,hB⟩)

theorem local_end_zero(z:Z):C.localH ⟨0,by simp⟩ z=z:=by
  rw[localH,dif_pos (by norm_num)]
  unfold up
  have he:radUp ⟨0,by norm_num,by norm_num⟩ (C.collar.symm z).1=(C.collar.symm z).1:=by apply Subtype.ext;unfold radUp;norm_num
  rw[he,C.collar.apply_symm_apply]

theorem local_end_one(z:Z):C.localH ⟨1,by simp⟩ z=C.map z:=by
  rw[localH,dif_neg (by norm_num),C.map_inside z]
  unfold down Data.inside
  have he:radDown ⟨1,by norm_num,by norm_num⟩ (C.collar.symm z).1=(C.collar.symm z).1:=by apply Subtype.ext;unfold radDown;norm_num
  rw[he]

theorem local_avoids(t:I)(z:Z):C.localH t z∈closure U\{C.x}:=by
  unfold localH
  split_ifs with h
  · unfold up
    refine ⟨(C.collar _).2.1,?_⟩
    intro he
    have hx:C.x∈K:=C.root
    exact (C.collar _).2.2 ((mem_singleton_iff.1 he).symm▸hx)
  · unfold down
    have ht:(radDown ⟨t,le_of_lt (lt_of_not_ge h),t.2.2⟩ (C.collar.symm z).1:ℝ)∈Ioc (0:ℝ) 1:=(radDown _ _).2
    refine ⟨C.round_closed _ _ ⟨ht.1.le,ht.2⟩,?_⟩
    intro he
    have hN:=congrArg (fun w=>‖C.β.symm w‖) (mem_singleton_iff.1 he)
    rw[C.round_norm _ _ ht.1.le] at hN
    have h0:‖C.β.symm C.x‖=0:=by simp[Data.x]
    rw[h0] at hN
    exact ht.1.ne' hN

/-- Exact outer pointwise agreement throughout the radial homotopy. -/
theorem local_boundary(t:I)(u:B):
    C.localH t ⟨u,u.2.1,fun hu=>u.2.2 (C.open_disk.interior_eq.symm▸C.sub hu)⟩=u:=by
  let z:Z:=⟨u,u.2.1,fun hu=>u.2.2 (C.open_disk.interior_eq.symm▸C.sub hu)⟩
  have hz:C.collar.symm z=(⟨1,one_pos,le_rfl⟩,u):=by
    apply C.collar.injective
    rw[C.collar.apply_symm_apply]
    exact (Subtype.ext (C.outer u)).symm
  unfold localH
  split_ifs with h
  · unfold up
    rw[hz]
    have he:radUp ⟨t,t.2.1,h⟩ ⟨1,one_pos,le_rfl⟩=⟨1,one_pos,le_rfl⟩:=by apply Subtype.ext;unfold radUp;ring
    rw[he,C.outer]
  · unfold down
    rw[hz]
    have he:radDown ⟨t,le_of_lt (lt_of_not_ge h),t.2.2⟩ ⟨1,one_pos,le_rfl⟩=⟨1,one_pos,le_rfl⟩:=by apply Subtype.ext;unfold radDown;ring
    rw[he];exact C.round_outer u

end GeneralMultibrot.ActualPrimitiveLocalCollapse.Data
