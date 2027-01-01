/-
DL5 local reflection of a true partial free side. No periodic
global reflection on the larger obstacle is presumed. The positive
imaginary part fixes the real boundary orientation. Open mapping
at the reflected boundary gives inverse within-strip approach.
-/
module
public import GeneralMultibrot.ActualStarDiskIdealLimits
public import GeneralMultibrot.CanonicalQuadCore

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.ActualStarDiskIdealLimits
open GeneralMultibrot.CanonicalFullContinuum (cutSector)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

def lowBox (a b h:ℝ):Set ℂ:={z|z.re∈Ioo a b∧z.im∈Ioo 0 h}
def reflBox (a b h:ℝ):Set ℂ:={z|z.re∈Ioo a b∧z.im∈Ioo (-h) h}

lemma lowBox_open (a b h:ℝ):IsOpen (lowBox a b h):=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
lemma reflBox_open (a b h:ℝ):IsOpen (reflBox a b h):=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
lemma lowBox_strip {a b h:ℝ}:lowBox a b h⊆S h:=fun _ hz=>hz.2

/-- A local low rectangle of an actual analytic positive-imaginary
coordinate admits reflection across its real side with the two
strict physical signs. -/
theorem actual_horizontal_local_reflection {f:ℂ→ℂ}{h a b c d:ℝ}
    (hh:0<h)(hac:a<c)(hcd:c<d)(hdb:d<b)
    (fd:DifferentiableOn ℂ f (lowBox a b h))
    (fpos:∀z∈lowBox a b h,0<(f z).im)
    (flow:∀ε>0,∃δ>0,∀z∈lowBox a b h,z.im<δ→(f z).im<ε):
    ∃r>0,r<h∧∃E:ℂ→ℂ,DifferentiableOn ℂ E (reflBox c d r)∧
      EqOn E f (lowBox c d r)∧(∀x∈Ioo c d,(E (x:ℂ)).im=0)∧
      (∀z∈reflBox c d r,z.im<0→(E z).im<0)∧
      ∀z∈reflBox c d r,0<z.im→0<(E z).im:=by
  let g:ℂ→ℂ:=fun z=>-I*f (I*z)
  have hm:MapsTo (fun z:ℂ=>I*z) (cutSector h (-b) (-a)) (lowBox a b h):=by
    intro z hz
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩:=hz
    change (I*z).re∈Ioo a b∧(I*z).im∈Ioo 0 h
    simp [mul_re,mul_im]
    exact ⟨⟨by linarith,by linarith⟩,hx,hx'⟩
  have gd:DifferentiableOn ℂ g (cutSector h (-b) (-a)):=
    (fd.comp (by fun_prop) hm).const_mul _
  have gp:∀z∈cutSector h (-b) (-a),0<(g z).re:=by
    intro z hz;simpa [g,mul_re] using fpos _ (hm hz)
  have gl:∀ε>0,∃δ>0,∀z∈cutSector h (-b) (-a),z.re<δ→(g z).re<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hL⟩:=flow ε hε
    exact ⟨δ,hδ,fun z hz hzδ=>by simpa [g,mul_re] using hL _ (hm hz) (by simpa [mul_im] using hzδ)⟩
  obtain ⟨r,hr,hrh,L,Ld,Le,L0,Ln⟩:=actual_local_rect_log_reflection hh
    (show -b < -d by linarith) (show -d < -c by linarith) (show -c < -a by linarith) gd gp gl
  let E:ℂ→ℂ:=fun z=>I*L (-I*z)
  have hR:MapsTo (fun z:ℂ=>-I*z) (reflBox c d r) (Ioo (-r) r ×ℂ Ioo (-d) (-c)):=by
    intro z hz
    rw [mem_reProdIm]
    change (-I*z).re∈Ioo (-r) r∧(-I*z).im∈Ioo (-d) (-c)
    simp [mul_re,mul_im]
    exact ⟨hz.2,by constructor <;> linarith [hz.1.1,hz.1.2]⟩
  have hP:MapsTo (fun z:ℂ=>-I*z) (lowBox c d r) (cutSector r (-d) (-c)):=by
    intro z hz
    change (-I*z).re∈Ioo 0 r∧(-I*z).im∈Ioo (-d) (-c)
    simp [mul_re,mul_im]
    exact ⟨hz.2,by constructor <;> linarith [hz.1.1,hz.1.2]⟩
  have hE:EqOn E f (lowBox c d r):=by
    intro z hz
    dsimp [E]
    rw [Le (hP hz)]
    dsimp [g]
    rw [show I*(-I*z)=z by linear_combination (-z)*I_sq]
    linear_combination -(f z)*I_sq
  refine ⟨r,hr,hrh,E,(Ld.comp (by fun_prop) hR).const_mul _,hE,?_ ,?_ ,?_⟩
  · intro x hx
    have he:(-I*(x:ℂ))=((-x:ℝ):ℂ)*I:=by push_cast;ring
    change (I*L (-I*(x:ℂ))).im=0
    rw [he]
    simpa only [mul_im,I_re,zero_mul,I_im,one_mul,zero_add] using L0 (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
  · intro z hz hneg
    have hw:(-I*z)∈Ioo (-r) 0 ×ℂ Ioo (-d) (-c):=by
      rw [mem_reProdIm]
      change (-I*z).re∈Ioo (-r) 0∧(-I*z).im∈Ioo (-d) (-c)
      simp [mul_re,mul_im]
      exact ⟨⟨hz.2.1,hneg⟩,by constructor <;> linarith [hz.1.1,hz.1.2]⟩
    simpa [E,mul_im] using Ln _ hw
  · intro z hz hp
    have hzL:z∈lowBox c d r:=⟨hz.1,hp,hz.2.2⟩
    rw [hE hzL]
    exact fpos _ ⟨⟨hac.trans hz.1.1,hz.1.2.trans hdb⟩,hp,hz.2.2.trans hrh⟩

/-- On a reflected actual lower side, the derivative of its real
coordinate is nonnegative. No boundary derivative nonzero assertion
is necessary for monotonicity. -/
theorem actual_horizontal_axis_derivative {E:ℂ→ℂ}{a b r:ℝ}
    (hr:0<r)(Ed:DifferentiableOn ℂ E (reflBox a b r))
    (E0:∀x∈Ioo a b,(E (x:ℂ)).im=0)
    (Ep:∀z∈reflBox a b r,0<z.im→0<(E z).im)
    {x:ℝ}(hx:x∈Ioo a b):
    ∃ D:ℝ,0≤D∧HasDerivAt (fun t:ℝ=>(E (t:ℂ)).re) D x:=by
  have hxR:(x:ℂ)∈reflBox a b r:=by exact ⟨by simpa using hx,by simp [hr]⟩
  have hd:HasDerivAt E (deriv E (x:ℂ)) (x:ℂ):=
    (Ed.differentiableAt ((reflBox_open _ _ _).mem_nhds hxR)).hasDerivAt
  have hV:HasDerivAt (fun t:ℝ=>(E ((x:ℂ)+(t:ℂ)*I)).im) (deriv E (x:ℂ)).re 0:=by
    have hArg:HasDerivAt (fun z:ℂ=>(x:ℂ)+z*I) I 0:=by simpa using ((hasDerivAt_id' (0:ℂ)).mul_const I).const_add (x:ℂ)
    have hd':HasDerivAt E (deriv E (x:ℂ)) ((x:ℂ)+(0:ℂ)*I):=by simpa using hd
    have hComp:HasDerivAt (fun z:ℂ=>E ((x:ℂ)+z*I)) (deriv E (x:ℂ)*I) 0:=hd'.comp 0 hArg
    convert (hComp.const_mul (-I)).real_of_complex using 1 <;> simp [mul_re,mul_im]
  have hPos:0≤(deriv E (x:ℂ)).re:=by
    apply ge_of_tendsto hV.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have he:=Ep ((x:ℂ)+(t:ℂ)*I) (by exact ⟨by simpa using hx,by simpa using And.intro ((neg_neg_of_pos hr).trans ht.1) ht.2⟩) (by simpa using ht.1)
    simp only [ofReal_zero,zero_mul,add_zero,E0 x hx,sub_zero,smul_eq_mul]
    simpa only [zero_add] using mul_nonneg (inv_nonneg.mpr ht.1.le) he.le
  exact ⟨_,hPos,hd.real_of_complex⟩

end GeneralMultibrot.ActualDLRealAttachment
