/- A noncritical angular phase contained in a genuine arc of width
strictly less than 1/d has an exact positive oriented hole image.
This preserves which endpoint is which; no finite-sheet endpoint
identification or orientation swap is allowed. Its shorter angular
chord length obeys the literal min(dL,1-dL) recurrence. -/
module
public import GeneralMultibrot.ActualPrimitiveCriticalMajorGap
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualPrimitiveAngularGapSpan GeneralMultibrot.ActualPrimitiveCriticalMajorGap
namespace GeneralMultibrot.ActualPrimitivePositivePhaseGapImage
set_option maxHeartbeats 2400000

def shortGapLength (a b:ℝ):ℝ:=min (b-a) (1-(b-a))

theorem actual_positive_phase_gap_image {d:ℕ}(hd:2≤d){S T:Set ℂ}
    (hImage:(fun z:ℂ=>z^d) ''S=T)
    {l r:ℝ}(hlr:l≤r)(hWidth:r-l<1/(d:ℝ))
    (hS:S⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈S)(hr:phaseAngle r∈S)
    {a b:ℝ}(G:AngleGap S a b):
    ∃A B:ℝ,AngleGap T A B∧phaseAngle A=(phaseAngle a)^d∧
      phaseAngle B=(phaseAngle b)^d∧
      shortGapLength A B=min ((d:ℝ)*shortGapLength a b) (1-(d:ℝ)*shortGapLength a b):=by
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hWidth₂:r-l<1/2:=hWidth.trans_le (one_div_le_one_div_of_le (by norm_num) hdR)
  have hSpan:(d:ℝ)*r<(d:ℝ)*l+1:=by
    have h: (r-l)*(d:ℝ)<1:=(lt_div_iff₀ hd0).1 hWidth
    linarith
  have hT:T⊆phaseAngle ''Icc ((d:ℝ)*l) ((d:ℝ)*r):=by
    rw[←hImage]
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨t,ht,he⟩:=hS hw
    exact ⟨(d:ℝ)*t,⟨mul_le_mul_of_nonneg_left ht.1 hd0.le,mul_le_mul_of_nonneg_left ht.2 hd0.le⟩,
      by rw[phaseAngle_pow,he]⟩
  have hTl:phaseAngle ((d:ℝ)*l)∈T:=by
    rw[phaseAngle_pow,←hImage];exact mem_image_of_mem _ hl
  have hTr:phaseAngle ((d:ℝ)*r)∈T:=by
    rw[phaseAngle_pow,←hImage];exact mem_image_of_mem _ hr
  obtain ⟨k,hCase⟩:=actual_oriented_gap_representatives hlr (by linarith) hS hl hr G
  let a₀:=a+(k:ℝ)
  let b₀:=b+(k:ℝ)
  have G₀:AngleGap S a₀ b₀:=G.translate k
  have ha₀:phaseAngle a₀=phaseAngle a:=phaseAngle_add_int a k
  have hb₀:phaseAngle b₀=phaseAngle b:=phaseAngle_add_int b k
  rcases hCase with h|h
  · let A:ℝ:=(d:ℝ)*a₀
    let B:ℝ:=(d:ℝ)*b₀
    have hAB:AngleGap T A B:=by
      refine ⟨mul_lt_mul_of_pos_left G₀.lt hd0,?_,?_,?_,?_⟩
      · have hA:(d:ℝ)*l≤A:=mul_le_mul_of_nonneg_left h.1.1 hd0.le
        have hB:B≤(d:ℝ)*r:=mul_le_mul_of_nonneg_left h.2.2 hd0.le
        linarith
      · change phaseAngle ((d:ℝ)*a₀)∈T
        rw[phaseAngle_pow,←hImage]
        exact mem_image_of_mem _ G₀.left
      · change phaseAngle ((d:ℝ)*b₀)∈T
        rw[phaseAngle_pow,←hImage]
        exact mem_image_of_mem _ G₀.right
      · intro x hx hxT
        rw[←hImage] at hxT
        obtain ⟨w,hw,he⟩:=hxT
        obtain ⟨t,ht,htw⟩:=hS hw
        have hxI:x∈Ico ((d:ℝ)*l) ((d:ℝ)*l+1):=⟨
          (mul_le_mul_of_nonneg_left h.1.1 hd0.le).trans hx.1.le,
          hx.2.trans_le ((mul_le_mul_of_nonneg_left h.2.2 hd0.le).trans hSpan.le)⟩
        have htI:(d:ℝ)*t∈Ico ((d:ℝ)*l) ((d:ℝ)*l+1):=⟨
          mul_le_mul_of_nonneg_left ht.1 hd0.le,(mul_le_mul_of_nonneg_left ht.2 hd0.le).trans_lt hSpan⟩
        have hPhase:phaseAngle ((d:ℝ)*t)=phaseAngle x:=by rw[phaseAngle_pow,htw];exact he
        have heq: (d:ℝ)*t=x:=
          GeneralMultibrot.ActualAKLSRelativeCircleOrder.actual_unique_angle_one_turn htI hxI hPhase
        exact G₀.empty t ⟨(lt_of_mul_lt_mul_left (heq.symm ▸ hx.1) hd0.le),
          (lt_of_mul_lt_mul_left (heq.symm ▸ hx.2) hd0.le)⟩ (htw.symm ▸ hw)
    refine ⟨A,B,hAB,by rw[show A=(d:ℝ)*a₀ from rfl,phaseAngle_pow,ha₀],
      by rw[show B=(d:ℝ)*b₀ from rfl,phaseAngle_pow,hb₀],?_⟩
    have hL:b-a≤1/2:=by linarith[h.1.1,h.2.2,hWidth₂]
    have hL':shortGapLength a b=b-a:=min_eq_left (by linarith)
    rw[hL']
    unfold shortGapLength
    have he:B-A=(d:ℝ)*(b-a):=by dsimp[A,B,a₀,b₀];ring
    rw[he]
  · let A:ℝ:=(d:ℝ)*r
    let B:ℝ:=(d:ℝ)*l+1
    have hAB:AngleGap T A B:=actual_exterior_gap_of_span
      (mul_le_mul_of_nonneg_left hlr hd0.le) hSpan hT hTl hTr
    have haE:phaseAngle r=phaseAngle a:=h.1 ▸ ha₀
    have hbE:phaseAngle (l+1)=phaseAngle b:=h.2 ▸ hb₀
    have hbP:phaseAngle B=(phaseAngle b)^d:=by
      change phaseAngle ((d:ℝ)*l+1)=(phaseAngle b)^d
      rw[show (d:ℝ)*l+1=(d:ℝ)*l+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int,phaseAngle_pow]
      exact congrArg (fun z:ℂ=>z^d) (by
        rw[←hbE,show l+1=l+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int])
    refine ⟨A,B,hAB,by rw[show A=(d:ℝ)*r from rfl,phaseAngle_pow,haE],hbP,?_⟩
    have hLen:b-a=1-(r-l):=by linarith[h.1,h.2]
    have hShort:shortGapLength a b=r-l:=by
      unfold shortGapLength
      rw[hLen,min_eq_right (by linarith)]
      ring
    rw[hShort]
    unfold shortGapLength
    have he:B-A=1-(d:ℝ)*(r-l):=by dsimp[A,B];ring
    rw[he,show 1-(1-(d:ℝ)*(r-l))=(d:ℝ)*(r-l) by ring,min_comm]

end GeneralMultibrot.ActualPrimitivePositivePhaseGapImage
