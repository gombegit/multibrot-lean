/- A genuine positive collar push is the already constructed radial
compression in a reflected smaller ring.  The smaller contour is
at positive physical height 1/8; the original boundary has
reflected coordinate 1/4.  Therefore every positive push time sends
the actual boundary strictly into the thin interior, while fixing
all other disjoint rings. -/
module
public import GeneralMultibrot.PrimitiveRingCompression
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped unitInterval Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.PrimitiveRingCompression
namespace GeneralMultibrot.PrimitiveRingPositivePush
set_option maxHeartbeats 1700000
variable {X:Type}[TopologicalSpace X][T2Space X](C:GeneralMultibrot.RouteOrder.Ring X)

def reflectArg:(ℝ×ℝ)≃ₜ(ℝ×ℝ) where
  toFun z:=(z.1,1/8-z.2/2)
  invFun z:=(z.1,1/4-2*z.2)
  left_inv:=fun z=>Prod.ext rfl (by ring)
  right_inv:=fun z=>Prod.ext rfl (by ring)
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

theorem reflect_arg_in {r:ℝ}(hr:r∈Ioo (-1:ℝ) 1):
    1/8-r/2∈Ioo (-1:ℝ) 1:=by constructor <;> linarith [hr.1,hr.2]

def reflectRing:GeneralMultibrot.RouteOrder.Ring X where
  E z:=C.E (reflectArg z)
  cont:=C.cont.comp reflectArg.continuous.continuousOn (fun z hz=>⟨trivial,reflect_arg_in hz.2⟩)
  opn O hO hOpen:=by
    change IsOpen ((C.E∘reflectArg) '' O)
    have he : (C.E ∘ reflectArg) '' O = C.E '' (reflectArg '' O) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨reflectArg z,mem_image_of_mem _ hz,rfl⟩
      · rintro ⟨z,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨y,hy,rfl⟩
    rw [he]
    exact C.opn _ (by rintro _ ⟨z,hz,rfl⟩;exact ⟨trivial,reflect_arg_in (hO hz).2⟩) (reflectArg.isOpenMap _ hOpen)
  per s r hr:=C.per s _ (reflect_arg_in hr)
  inj s s' r hr r' hr' he:=by
    have he':C.E (s,1/8-r/2)=C.E (s',1/8-r'/2):=he
    obtain ⟨hR,n,hn⟩:=C.inj s s' _ (reflect_arg_in hr) _ (reflect_arg_in hr') he'
    exact ⟨by linarith,n,hn⟩

theorem reflected_band_sub:band (reflectRing C)⊆band C:=by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨reflectArg z,⟨trivial,reflect_arg_in hz.2⟩,rfl⟩

def push (s:unitInterval)(x:X):X:=compress (reflectRing C) s x
theorem push_cont:Continuous (fun z:unitInterval×X=>push C z.1 z.2):=compress_continuous _
@[simp] theorem push_zero (x:X):push C 0 x=x:=compress_zero _ _
theorem push_off_band (s:unitInterval){x:X}(hx:x∉band C):push C s x=x:=
  compress_off_support _ _ _ (fun h=>hx (reflected_band_sub C (support_sub _ h)))

/-- Any old positive ring point remains on the same positive side;
the actual original boundary moves to real height s/8. -/
theorem push_ring_point (s:unitInterval)(a r:ℝ)(hr:r∈Ioo (-1:ℝ) 1):
    ∃r'∈Ioo (-1:ℝ) 1,r≤r'∧push C s (C.E (a,r))=C.E (a,r'):=by
  by_cases hb:C.E (a,r)∈band (reflectRing C)
  · obtain ⟨z,hz,hEq⟩:=hb
    have hEq':C.E (z.1,1/8-z.2/2)=C.E (a,r):=hEq
    obtain ⟨hR,n,hn⟩:=C.inj z.1 a _ (reflect_arg_in hz.2) r hr hEq'
    let r':ℝ:=1/8-crush s z.2/2
    have hr':r'∈Ioo (-1:ℝ) 1:=reflect_arg_in (crush_lt s hz.2)
    have hcr:crush s z.2≤z.2:=by
      unfold crush
      exact sub_le_self _ (mul_nonneg s.property.1 (le_min (le_max_right _ _) (le_max_right _ _)))
    refine ⟨r',hr',by dsimp [r'];linarith,?_⟩
    rw [←hEq]
    change compress (reflectRing C) s ((reflectRing C).E (z.1,z.2))=C.E (a,r')
    rw [compress_repr _ _ _ _ hz.2]
    change C.E (z.1,r')=C.E (a,r')
    rw [hn,per_int C _ _ hr' n]
  · refine ⟨r,hr,le_rfl,?_⟩
    unfold push
    exact compress_off_support _ _ _ (fun h=>hb (support_sub _ h))

theorem push_circle_formula (s:unitInterval)(a:ℝ):
    push C s (C.c a)=C.E (a,(s:ℝ)/8):=by
  have he:(reflectRing C).E (a,1/4)=C.c a:=by change C.E (a,1/8-(1/4:ℝ)/2)=C.E (a,0);norm_num
  rw [←he]
  change compress (reflectRing C) s ((reflectRing C).E (a,1/4))=_
  rw [compress_repr _ _ _ _ (by norm_num)]
  change C.E (a,1/8-crush s (1/4)/2)=_
  congr 1
  congr 1
  unfold crush
  norm_num
  ring

variable {V W:Set X}
theorem push_preserves_side (h:Side V C)(s:unitInterval){x:X}(hx:x∈V):push C s x∈V:=by
  by_cases hB:x∈band C
  · obtain ⟨z,hz,rfl⟩:=hB
    obtain ⟨r,hr,hR,he⟩:=push_ring_point C s z.1 z.2 hz.2
    rw [he]
    exact (h _ _ hr).2 (((h _ _ hz.2).1 hx).trans hR)
  · rw [push_off_band C s hB]
    exact hx

section FiniteRings
variable {ι:Type}[Fintype ι][DecidableEq ι](R:ι→GeneralMultibrot.RouteOrder.Ring X)
variable (hSide:∀i,Side V (R i))
variable (hDis:Pairwise (Disjoint on fun i=>band (R i)))
variable (hW:W=V\⋃i,range (R i).c)

include hSide hDis hW in
theorem positive_ring_thin (i:ι)(a r:ℝ)(hr:r∈Ioo (0:ℝ) 1):
    (R i).E (a,r)∈W:=by
  rw [hW]
  refine ⟨(hSide i a r ⟨by linarith [hr.1],hr.2⟩).2 hr.1.le,?_⟩
  intro h
  obtain ⟨j,s,he⟩:=mem_iUnion.1 h
  have hi:(R i).E (a,r)∈band (R i):=⟨(a,r),⟨trivial,⟨by linarith [hr.1],hr.2⟩⟩,rfl⟩
  have hj:(R i).E (a,r)∈band (R j):=⟨(s,0),⟨trivial,by norm_num⟩,he⟩
  by_cases hij:i=j
  · subst j
    have hr0:=((R i).inj a s r ⟨by linarith [hr.1],hr.2⟩ 0 (by norm_num) he.symm).1
    exact hr.1.ne' hr0
  · exact disjoint_left.1 (hDis hij) hi hj

include hSide hDis hW in
theorem one_push_preserves_thin (i:ι)(s:unitInterval){x:X}(hx:x∈W):
    push (R i) s x∈W:=by
  by_cases hB:x∈band (R i)
  · obtain ⟨z,hz,rfl⟩:=hB
    have hxV:(R i).E z∈V:=by rw [hW] at hx;exact hx.1
    have hz0:0≤z.2:=(hSide i _ _ hz.2).1 hxV
    have hz':0<z.2:=by
      by_contra! h
      have he:z.2=0:=le_antisymm h hz0
      rw [hW] at hx
      exact hx.2 (mem_iUnion.2 ⟨i,z.1,by change (R i).E (z.1,0)=(R i).E z;rw [←he]⟩)
    obtain ⟨r,hr,hR,he⟩:=push_ring_point (R i) s z.1 z.2 hz.2
    rw [he]
    exact positive_ring_thin R hSide hDis hW i z.1 r ⟨hz'.trans_le hR,hr.2⟩
  · rw [push_off_band _ _ hB]
    exact hx

include hSide hDis hW in
theorem one_push_circle_thin (i:ι)(s:unitInterval)(hs:0<(s:ℝ)){x:X}(hx:x∈range (R i).c):
    push (R i) s x∈W:=by
  obtain ⟨a,rfl⟩:=hx
  rw [push_circle_formula]
  exact positive_ring_thin R hSide hDis hW i a _ ⟨div_pos hs (by norm_num),by linarith [s.property.2]⟩

include hDis in
theorem one_push_other_circle (i j:ι)(hij:i≠j)(s:unitInterval){x:X}(hx:x∈range (R j).c):
    push (R i) s x=x:=by
  have hj:x∈band (R j):=by obtain ⟨a,rfl⟩:=hx;exact ⟨(a,0),⟨trivial,by norm_num⟩,rfl⟩
  exact push_off_band _ _ (fun hi=>disjoint_left.1 (hDis hij) hi hj)

def listPush (L:List ι)(s:unitInterval)(x:X):X:=L.foldl (fun y i=>push (R i) s y) x

theorem list_push_continuous (L:List ι):Continuous (fun z:unitInterval×X=>listPush R L z.1 z.2):=by
  induction L with
  | nil=>exact continuous_snd
  | cons i L ih=>
    change Continuous (fun z:unitInterval×X=>listPush R L z.1 (push (R i) z.1 z.2))
    exact ih.comp (continuous_fst.prodMk (push_cont (R i)))

theorem list_push_zero (L:List ι)(x:X):listPush R L 0 x=x:=by
  induction L generalizing x with
  | nil=>rfl
  | cons i L ih=>change listPush R L 0 (push (R i) 0 x)=x;rw [push_zero,ih]

include hSide in
theorem list_push_preserves_side (L:List ι)(s:unitInterval){x:X}(hx:x∈V):
    listPush R L s x∈V:=by
  induction L generalizing x with
  | nil=>exact hx
  | cons i L ih=>exact ih (push_preserves_side (R i) (hSide i) s hx)

include hSide hDis hW in
theorem list_push_preserves_thin (L:List ι)(s:unitInterval){x:X}(hx:x∈W):
    listPush R L s x∈W:=by
  induction L generalizing x with
  | nil=>exact hx
  | cons i L ih=>exact ih (one_push_preserves_thin R hSide hDis hW i s hx)

include hSide hDis hW in
theorem list_push_circle (L:List ι)(s:unitInterval)(hs:0<(s:ℝ)){j:ι}(hj:j∈L){x:X}(hx:x∈range (R j).c):
    listPush R L s x∈W:=by
  induction L generalizing x with
  | nil=>simp at hj
  | cons i L ih=>
    by_cases he:i=j
    · subst i
      exact list_push_preserves_thin R hSide hDis hW L s (one_push_circle_thin R hSide hDis hW j s hs hx)
    · change listPush R L s (push (R i) s x)∈W
      rw [one_push_other_circle R hDis i j he s hx]
      exact ih ((List.mem_cons.1 hj).resolve_left (Ne.symm he)) hx

def fullPush (z:unitInterval×X):X:=listPush R (Finset.univ.toList) z.1 z.2

include hSide hDis hW in
/-- Finite disjoint actual boundary rings jointly push every marked
closed point into the literal thin exterior at every positive
time, preserve the original thin exterior for all times, and are
the identity at zero. -/
theorem actual_full_positive_push:
    Continuous (fullPush R)∧(∀x,fullPush R (0,x)=x)∧
    (∀s x,x∈W→fullPush R (s,x)∈W)∧
    ∀s:unitInterval,0<(s:ℝ)→∀x∈V,fullPush R (s,x)∈W:=by
  refine ⟨list_push_continuous R _,list_push_zero R _,list_push_preserves_thin R hSide hDis hW _,?_⟩
  intro s hs x hx
  by_cases hW':x∈W
  · exact list_push_preserves_thin R hSide hDis hW _ s hW'
  · have hB:x∈⋃i,range (R i).c:=by
      by_contra! hN
      exact hW' (hW.symm ▸ ⟨hx,hN⟩)
    obtain ⟨j,hj⟩:=mem_iUnion.1 hB
    exact list_push_circle R hSide hDis hW _ s hs (by simp) hj
end FiniteRings
end GeneralMultibrot.PrimitiveRingPositivePush
