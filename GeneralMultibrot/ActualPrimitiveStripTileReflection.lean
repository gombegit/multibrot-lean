/- Reconstructed whole-plane topology of the genuine reflected strip
equivalence. Reflection is literal on every closed translated tile.
No boundary regularity of compact physical holes is involved. -/
module
public import GeneralMultibrot.ActualPrimitiveTopologicalStripCover
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Algebra.Ring.Int.Parity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
namespace GeneralMultibrot.ActualPrimitiveStripTileReflection
set_option maxHeartbeats 3600000

def closedBand (h:ℝ):Set ℂ:={z|0≤z.re∧z.re≤h}
def tile(h:ℝ)(n:ℤ):Set ℂ:={z|(n:ℝ)*h≤z.re∧z.re≤((n:ℝ)+1)*h}

/-- Lowering and raising the actual reflected tile use the same
parity. They are inverse affine isometries. -/
def lower(h:ℝ)(n:ℤ)(z:ℂ):ℂ:=if Even n then z-(n:ℂ)*(h:ℂ) else
  ((n:ℂ)+1)*(h:ℂ)-conj z
def raise(h:ℝ)(n:ℤ)(z:ℂ):ℂ:=if Even n then z+(n:ℂ)*(h:ℂ) else
  ((n:ℂ)+1)*(h:ℂ)-conj z

lemma lower_raise(h:ℝ)(n:ℤ)(z:ℂ):lower h n (raise h n z)=z:=by
  classical
  by_cases hn:Even n
  · simp[lower,raise,hn]
  · simp[lower,raise,hn,map_sub,map_mul] <;> ring

lemma raise_lower(h:ℝ)(n:ℤ)(z:ℂ):raise h n (lower h n z)=z:=by
  classical
  by_cases hn:Even n
  · simp[lower,raise,hn]
  · simp[lower,raise,hn,map_sub,map_mul] <;> ring

lemma lower_maps(h:ℝ)(n:ℤ):MapsTo (lower h n) (tile h n) (closedBand h):=by
  intro z hz
  by_cases hn:Even n
  · simp only[lower,if_pos hn,closedBand,mem_setOf_eq,sub_re,mul_re,intCast_re,
      ofReal_re,intCast_im,ofReal_im,mul_zero,sub_zero]
    exact ⟨by linarith[hz.1],by linarith[hz.2]⟩
  · simp only[lower,if_neg hn,closedBand,mem_setOf_eq,sub_re,mul_re,add_re,add_im,
      intCast_re,ofReal_re,intCast_im,ofReal_im,one_re,one_im,add_zero,mul_zero,sub_zero,conj_re]
    exact ⟨by linarith[hz.2],by linarith[hz.1]⟩

lemma raise_maps(h:ℝ)(n:ℤ):MapsTo (raise h n) (closedBand h) (tile h n):=by
  intro z hz
  by_cases hn:Even n
  · simp only[raise,if_pos hn,tile,mem_setOf_eq,add_re,mul_re,intCast_re,ofReal_re,
      intCast_im,ofReal_im,mul_zero,sub_zero]
    exact ⟨by linarith[hz.1],by linarith[hz.2]⟩
  · simp only[raise,if_neg hn,tile,mem_setOf_eq,sub_re,mul_re,add_re,add_im,
      intCast_re,ofReal_re,intCast_im,ofReal_im,one_re,one_im,add_zero,mul_zero,sub_zero,conj_re]
    exact ⟨by linarith[hz.2],by linarith[hz.1]⟩

lemma lower_cont(h:ℝ)(n:ℤ):Continuous (lower h n):=by
  classical
  unfold lower
  split_ifs <;> fun_prop
lemma raise_cont(h:ℝ)(n:ℤ):Continuous (raise h n):=by
  classical
  unfold raise
  split_ifs <;> fun_prop

def tileIndex(h:ℝ)(z:ℂ):ℤ:=⌊z.re/h⌋
lemma tileIndex_mem {h:ℝ}(hh:0<h)(z:ℂ):z∈tile h (tileIndex h z):=by
  have hL:=Int.floor_le (z.re/h)
  have hU:=Int.lt_floor_add_one (z.re/h)
  exact ⟨(le_div_iff₀ hh).1 hL,((div_lt_iff₀ hh).1 hU).le⟩
lemma tileIndex_upper {h:ℝ}(hh:0<h)(z:ℂ):
    z.re<((tileIndex h z:ℝ)+1)*h:=(div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)

lemma tileIndex_or_next {h:ℝ}(hh:0<h){z:ℂ}{n:ℤ}(hz:z∈tile h n):
    tileIndex h z=n∨tileIndex h z=n+1:=by
  have hA:(n:ℝ)≤z.re/h:=(le_div_iff₀ hh).2 hz.1
  have hB:z.re/h≤(n:ℝ)+1:=(div_le_iff₀ hh).2 hz.2
  have hL:n≤tileIndex h z:=Int.le_floor.2 hA
  have hU:tileIndex h z≤n+1:=by
    have h:= (Int.floor_le (z.re/h)).trans hB
    exact_mod_cast h
  omega

lemma adjacent_lower_eq {h:ℝ}{n:ℤ}{z:ℂ}(hz:z.re=((n:ℝ)+1)*h):
    lower h n z=lower h (n+1) z:=by
  classical
  by_cases hn:Even n
  · have hn':¬ Even (n+1):=fun he=>(Int.not_even_iff_odd.2 (even_add_one.1 he)) hn
    simp only[lower,if_pos hn,if_neg hn',Int.cast_add,Int.cast_one]
    apply Complex.ext <;> simp[mul_re,mul_im] <;> nlinarith[hz]
  · have hn':Even (n+1):=even_add_one.2 (Int.not_even_iff_odd.1 hn)
    simp only[lower,if_neg hn,if_pos hn',Int.cast_add,Int.cast_one]
    apply Complex.ext <;> simp[mul_re,mul_im] <;> nlinarith[hz]

lemma adjacent_lower_re {h:ℝ}{n:ℤ}{z:ℂ}(hz:z.re=((n:ℝ)+1)*h):
    (lower h n z).re=if Even n then h else 0:=by
  classical
  by_cases hn:Even n <;> simp[lower,hn,mul_re,hz] <;> ring

lemma adjacent_raise_eq {k:ℝ}{n:ℤ}{w:ℂ}(hw:w.re=if Even n then k else 0):
    raise k n w=raise k (n+1) w:=by
  classical
  by_cases hn:Even n
  · have hn':¬ Even (n+1):=fun he=>(Int.not_even_iff_odd.2 (even_add_one.1 he)) hn
    simp only[if_pos hn] at hw
    simp only[raise,if_pos hn,if_neg hn',Int.cast_add,Int.cast_one]
    apply Complex.ext <;> simp[mul_re,mul_im] <;> nlinarith[hw]
  · have hn':Even (n+1):=even_add_one.2 (Int.not_even_iff_odd.1 hn)
    simp only[if_neg hn] at hw
    simp only[raise,if_neg hn,if_pos hn',Int.cast_add,Int.cast_one]
    apply Complex.ext <;> simp[mul_re,mul_im] <;> nlinarith[hw]

structure ClosedStripPair (h k:ℝ)(T R:ℂ→ℂ):Prop where
  Tc:ContinuousOn T (closedBand h)
  Rc:ContinuousOn R (closedBand k)
  Tm:MapsTo T (closedBand h) (closedBand k)
  Rm:MapsTo R (closedBand k) (closedBand h)
  RT:∀z∈closedBand h,R (T z)=z
  TR:∀z∈closedBand k,T (R z)=z
  Tlow:∀z∈closedBand h,z.re=0→(T z).re=0
  Tup:∀z∈closedBand h,z.re=h→(T z).re=k
  Rlow:∀z∈closedBand k,z.re=0→(R z).re=0
  Rup:∀z∈closedBand k,z.re=k→(R z).re=h

def reflectedMap(h k:ℝ)(T:ℂ→ℂ)(z:ℂ):ℂ:=
  raise k (tileIndex h z) (T (lower h (tileIndex h z) z))

/-- The global definition agrees with every closed tile expression,
including at the seam where two floor representatives compete. -/
theorem actual_reflected_tile_formula {h k:ℝ}(hh:0<h){T R:ℂ→ℂ}(P:ClosedStripPair h k T R)
    {n:ℤ}{z:ℂ}(hz:z∈tile h n):
    reflectedMap h k T z=raise k n (T (lower h n z)):=by
  rcases tileIndex_or_next hh hz with he|he
  · simp[reflectedMap,he]
  · have hz':z.re=((n:ℝ)+1)*h:=by
      have h:= (tileIndex_mem hh z).1
      rw[he,Int.cast_add,Int.cast_one] at h
      exact le_antisymm hz.2 h
    have hw:=lower_maps h n hz
    have hT:(T (lower h n z)).re=if Even n then k else 0:=by
      by_cases hn:Even n
      · rw[if_pos hn];apply P.Tup _ hw
        simpa[hn] using adjacent_lower_re hz'
      · rw[if_neg hn];apply P.Tlow _ hw
        simpa[hn] using adjacent_lower_re hz'
    rw[reflectedMap,he,←adjacent_lower_eq hz',adjacent_raise_eq hT]

lemma tile_locallyFinite {h:ℝ}(hh:0<h):LocallyFinite (tile h):=by
  intro z
  let U:=ball z 1
  refine ⟨U,ball_mem_nhds z one_pos,?_⟩
  let M:ℤ:=⌈(‖z‖+1)/h+2⌉
  have hM: (‖z‖+1)/h+2≤(M:ℝ):=Int.le_ceil _
  apply (finite_Icc (-M) M).subset
  intro n hn
  obtain ⟨w,hw,hwU⟩:=hn
  have hNorm:‖w‖<‖z‖+1:=by
    have hDist:‖w-z‖<1:=by simpa[U,dist_eq_norm] using hwU
    have hTri:=norm_add_le (w-z) z
    rw[sub_add_cancel] at hTri
    linarith
  have hRe:=abs_re_le_norm w
  have hM1:0≤(‖z‖+1)/h:=by positivity
  have hL:-(M:ℝ)≤n:=by
    apply (le_of_mul_le_mul_right _ hh)
    have hA: (‖z‖+1)+2*h≤(M:ℝ)*h:=by
      have hh' := (mul_le_mul_of_nonneg_right hM hh.le)
      rwa[add_mul,div_mul_cancel₀ _ hh.ne'] at hh'
    nlinarith [hw.2,neg_abs_le w.re,mul_pos hh (show (0:ℝ)<1 by norm_num)]
  have hR:(n:ℝ)≤M:=by
    apply le_of_mul_le_mul_right _ hh
    have hA:(‖z‖+1)≤(M:ℝ)*h:=(div_le_iff₀ hh).1 (show (‖z‖+1)/h≤(M:ℝ) by linarith)
    nlinarith[hw.1,le_abs_self w.re]
  exact ⟨by exact_mod_cast hL,by exact_mod_cast hR⟩

theorem actual_reflected_map_continuous {h k:ℝ}(hh:0<h){T R:ℂ→ℂ}(P:ClosedStripPair h k T R):
    Continuous (reflectedMap h k T):=by
  have hCov:⋃n:ℤ,tile h n=univ:=subset_antisymm (subset_univ _) (fun z hz=>mem_iUnion.2 ⟨tileIndex h z,tileIndex_mem hh z⟩)
  apply (tile_locallyFinite hh).continuous hCov
  · intro n;exact (isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)
  · intro n
    have hC:ContinuousOn (raise k n∘T∘lower h n) (tile h n):=
      (raise_cont k n).continuousOn.comp (P.Tc.comp (lower_cont h n).continuousOn (lower_maps h n))
        (mapsTo_univ _ _)
    exact hC.congr (fun z hz=>(actual_reflected_tile_formula hh P hz))

theorem actual_reflected_whole_plane {h k:ℝ}(hh:0<h)(hk:0<k){T R:ℂ→ℂ}
    (P:ClosedStripPair h k T R):
    ∃H:ℂ≃ₜℂ,(∀n:ℤ,∀z∈tile h n,H z=raise k n (T (lower h n z)))∧
      EqOn H T (closedBand h)∧(∀z∈closedBand h,H z∈closedBand k):=by
  let P':ClosedStripPair k h R T:=⟨P.Rc,P.Tc,P.Rm,P.Tm,P.TR,P.RT,P.Rlow,P.Rup,P.Tlow,P.Tup⟩
  let H:=reflectedMap h k T
  let J:=reflectedMap k h R
  have hLeft:LeftInverse J H:=by
    intro z
    let n:=tileIndex h z
    have hz:z∈tile h n:=tileIndex_mem hh z
    have hz0:=lower_maps h n hz
    have ht:=P.Tm hz0
    have hm:H z∈tile k n:=by
      rw[show H z=raise k n (T (lower h n z)) from actual_reflected_tile_formula hh P hz]
      exact raise_maps k n ht
    change J (H z)=z
    rw[show J (H z)=raise h n (R (lower k n (H z))) from actual_reflected_tile_formula hk P' hm,
      show H z=raise k n (T (lower h n z)) from actual_reflected_tile_formula hh P hz,
      lower_raise,P.RT _ hz0,raise_lower]
  have hRight:RightInverse J H:=by
    intro z
    let n:=tileIndex k z
    have hz:z∈tile k n:=tileIndex_mem hk z
    have hz0:=lower_maps k n hz
    have hr:=P.Rm hz0
    have hm:J z∈tile h n:=by
      rw[show J z=raise h n (R (lower k n z)) from actual_reflected_tile_formula hk P' hz]
      exact raise_maps h n hr
    change H (J z)=z
    rw[show H (J z)=raise k n (T (lower h n (J z))) from actual_reflected_tile_formula hh P hm,
      show J z=raise h n (R (lower k n z)) from actual_reflected_tile_formula hk P' hz,
      lower_raise,P.TR _ hz0,raise_lower]
  let E:ℂ≃ₜℂ:=⟨⟨H,J,hLeft,hRight⟩,actual_reflected_map_continuous hh P,actual_reflected_map_continuous hk P'⟩
  have hEq:EqOn E T (closedBand h):=by
    intro z hz
    have hz':z∈tile h (0:ℤ):=by simpa[tile,closedBand] using hz
    change reflectedMap h k T z=T z
    rw[actual_reflected_tile_formula hh P hz']
    simp[raise,lower]
  exact ⟨E,fun _ z hz=>actual_reflected_tile_formula hh P hz,hEq,fun z hz=>hEq hz ▸ P.Tm hz⟩

end GeneralMultibrot.ActualPrimitiveStripTileReflection
