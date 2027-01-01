/- Exact conversion of the ordinary horizontal inclusion chart to
the degree-one vertical analytic end map used in the strict funnel
gain. No analytic continuation across the physical frontier. -/
module
public import GeneralMultibrot.ActualPrimitiveStripGain
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitiveStripGain
namespace GeneralMultibrot.ActualPrimitiveHorizontalEnd

theorem actual_horizontal_end_to_vertical {J:ℂ→ℂ}{h b:ℝ}
    (hd:DifferentiableOn ℂ J (S h))(hm:MapsTo J (S h) (S b))
    (hp:∀z∈S h,J (z+1)=J z+1)
    (hl:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(J z).im<ε):
    let G:ℂ→ℂ:=fun z=>-I*J (I*z)
    EndMap G h∧(∀z∈verticalStrip h,(G z).re<b):=by
  let G:ℂ→ℂ:=fun z=>-I*J (I*z)
  have hMap:MapsTo (fun z:ℂ=>I*z) (verticalStrip h) (S h):=by
    intro z hz
    simpa[S,verticalStrip] using hz
  have hper:=actual_peripheral_lift_int_shift (e:=1) (by simpa using hp)
  have hRe(z:ℂ):(G z).re=(J (I*z)).im:=by simp[G,mul_re]
  refine ⟨⟨(hd.comp (by fun_prop) hMap).const_mul (-I),?_,?_,?_⟩,?_⟩
  · intro z hz n
    change -I*J (I*(z+(n:ℂ)*I))=-I*J (I*z)+(n:ℂ)*I
    have he:I*(z+(n:ℂ)*I)=I*z+((-n:ℤ):ℂ):=by push_cast;linear_combination (n:ℂ)*I_sq
    rw[he,hper _ (hMap hz)]
    push_cast
    ring
  · intro z hz;rw[hRe];exact (hm (hMap hz)).1
  · intro ε hε
    obtain ⟨δ,hδ,hL⟩:=hl ε hε
    refine ⟨δ,hδ,?_⟩
    intro z hz hzr
    rw[hRe]
    exact hL _ (hMap hz) (by simpa using hzr)
  · intro z hz
    rw[hRe]
    exact (hm (hMap hz)).2

end GeneralMultibrot.ActualPrimitiveHorizontalEnd
