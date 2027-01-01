/- True finite holomorphic lifts of an actual regular horizontal
annular band. Each lift is defined on a slightly wider simply
connected rectangle; their mutually disjoint fundamental images
exhaust every actual physical preimage. No monodromy/closed-loop
classification or area estimate is assumed. -/
module
public import GeneralMultibrot.ActualAnalyticRingLevel
public import GeneralMultibrot.UnboundedPunctureCharts

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open scoped Real
namespace GeneralMultibrot.ActualFiniteStripBandLifts
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalQuadCore
set_option maxHeartbeats 2000000

def extendedBand (a b:ℝ):Set ℂ:=Ioo (-1/2:ℝ) (3/2) ×ℂ Ioo a b
def fundamentalBand (a b:ℝ):Set ℂ:=Ico (0:ℝ) 1 ×ℂ Ioo a b

theorem extendedBand_open (a b:ℝ):IsOpen (extendedBand a b):=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

theorem extendedBand_convex (a b:ℝ):Convex ℝ (extendedBand a b):=
  ((convex_Ioo (-1/2:ℝ) (3/2)).linear_preimage reLm).inter
    ((convex_Ioo a b).linear_preimage imLm)

theorem fundamentalBand_meas (a b:ℝ):MeasurableSet (fundamentalBand a b):=
  (measurableSet_Ico.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)

theorem fundamentalBand_sub (a b:ℝ):fundamentalBand a b⊆extendedBand a b:=by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩

theorem extendedBand_strip {h a b:ℝ}(ha:0≤a)(hb:b≤h):extendedBand a b⊆S h:=by
  intro z hz
  exact ⟨ha.trans_lt hz.2.1,hz.2.2.trans_le hb⟩

theorem fundamentalBand_inj {V K:Set ℂ}(A:RingCoordinates V K)
    {a b:ℝ}(ha:0≤a)(hb:b≤A.h):InjOn A.P (fundamentalBand a b):=by
  intro z hz w hw he
  have hzS:=extendedBand_strip ha hb (fundamentalBand_sub a b hz)
  have hwS:=extendedBand_strip ha hb (fundamentalBand_sub a b hw)
  obtain ⟨n,hn⟩:=A.fibers z hzS w hwS he
  have H:w.re=z.re+(n:ℝ):=by simpa using congrArg Complex.re hn
  have h1:(-1:ℤ)<n:=by exact_mod_cast (show (-1:ℝ)<(n:ℝ) by linarith [hz.1.1,hz.1.2,hw.1.1,hw.1.2])
  have h2:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [hz.1.1,hz.1.2,hw.1.1,hw.1.2])
  have hn0:n=0:=by omega
  simpa [hn0] using hn.symm

/-- Actual horizontal lifts from all base fibers of a true regular
holomorphic cover. Distinctness and exhaustion are proved by
genuine uniqueness of lifts on the convex extended band. -/
theorem actual_finite_strip_band_lifts {V K X Y:Set ℂ}(A:RingCoordinates V K)
    {F:ℂ→ℂ}(C:Cov F X Y){a b:ℝ}(ha:0≤a)(hab:a<b)(hb:b≤A.h)
    (hP:MapsTo A.P (extendedBand a b) Y){N:ℕ}
    (hN:∀y∈Y,Nonempty ({z:ℂ//z∈X∧F z=y}↪Fin N)):
    ∃e:ℕ,e≤N∧∃φ:Fin e→ℂ→ℂ,
      (∀i,DifferentiableOn ℂ (φ i) (extendedBand a b))∧
      (∀i,MapsTo (φ i) (extendedBand a b) X)∧
      (∀i,∀w∈extendedBand a b,F (φ i w)=A.P w)∧
      (∀i,∀w∈extendedBand a b,deriv (φ i) w≠0)∧
      (∀i,InjOn (φ i) (fundamentalBand a b))∧
      Pairwise (fun i j=>Disjoint (φ i '' fundamentalBand a b) (φ j '' fundamentalBand a b))∧
      (⋃ i,φ i '' fundamentalBand a b)=X∩F⁻¹'(A.P '' fundamentalBand a b):=by
  classical
  let R:=extendedBand a b
  let B:=fundamentalBand a b
  let w₀:ℂ:=((a+b)/2:ℝ)*I
  have hw₀:w₀∈R:=by
    change (w₀.re∈Ioo (-1/2:ℝ) (3/2))∧w₀.im∈Ioo a b
    dsimp [w₀]
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,zero_mul,
      sub_zero,zero_sub,add_zero]
    constructor <;> constructor <;> linarith
  let J:Type:={z:ℂ//z∈X∧F z=A.P w₀}
  obtain ⟨en⟩:=hN (A.P w₀) (hP hw₀)
  haveI:Finite J:=Finite.of_injective en en.injective
  letI:Fintype J:=Fintype.ofFinite J
  let e:=Fintype.card J
  have hCard:e≤N:=by
    dsimp [e]
    simpa using Fintype.card_le_of_injective en en.injective
  let j:Fin e≃J:=(Fintype.equivFin J).symm
  have hPd:DifferentiableOn ℂ A.P R:=A.chart.af.diff.mono (extendedBand_strip ha hb)
  have hLift:∀i:Fin e,∃Q:ℂ→ℂ,DifferentiableOn ℂ Q R∧MapsTo Q R X∧
      (∀w∈R,F (Q w)=A.P w)∧Q w₀=(j i).val:=fun i=>
    C.lift (extendedBand_open a b) (extendedBand_convex a b) hPd hP hw₀ (j i).2.1 (j i).2.2
  choose φ hdφ hmφ heφ h0φ using hLift
  have hDer:∀i,∀w∈R,deriv (φ i) w≠0:=by
    intro i w hw hZ
    have h1:HasDerivAt (F∘φ i) (deriv F (φ i w)*deriv (φ i) w) w:=
      (C.diff.differentiableAt (C.isOpen.mem_nhds (hmφ i hw))).hasDerivAt.comp w
        ((hdφ i).differentiableAt ((extendedBand_open a b).mem_nhds hw)).hasDerivAt
    have hEq:(F∘φ i)=ᶠ[𝓝 w] A.P:=by
      filter_upwards [(extendedBand_open a b).mem_nhds hw] with v hv using heφ i v hv
    have H:= (h1.congr_of_eventuallyEq hEq.symm).deriv
    rw [hZ,mul_zero] at H
    exact A.chart.af.deriv_ne _ (extendedBand_strip ha hb hw) H
  have hUniq {g h:ℂ→ℂ}(hg:ContinuousOn g R)(hh:ContinuousOn h R)(hgm:MapsTo g R X)(hge:∀w∈R,F (g w)=A.P w)
      (hhe:∀w∈R,F (h w)=A.P w){w:ℂ}(hw:w∈R)(he:g w=h w):∀v∈R,g v=h v:=by
    refine lift_eq (extendedBand_convex a b).isPreconnected hg hh (fun v hv=>?_)
      (fun v hv=>(hge v hv).trans (hhe v hv).symm) hw he
    have hY:F (g v)∈Y:=by rw [hge v hv];exact hP hv
    obtain ⟨D,hD,hgD,_,hI⟩:=C.exists_injOn (hgm hv) hY
    exact ⟨D,hD,hgD,hI⟩
  have hDistinct(i k:Fin e)(w:ℂ)(hw:w∈R)(he:φ i w=φ k w):i=k:=by
    have H:=hUniq (hdφ i).continuousOn (hdφ k).continuousOn (hmφ i) (heφ i) (heφ k) hw he w₀ hw₀
    rw [h0φ i,h0φ k] at H
    exact j.injective (Subtype.ext H)
  refine ⟨e,hCard,φ,hdφ,hmφ,heφ,hDer,?_,?_,?_⟩
  · intro i x hx y hy hEq
    have hxR:=fundamentalBand_sub a b hx
    have hyR:=fundamentalBand_sub a b hy
    exact fundamentalBand_inj A ha hb hx hy ((heφ i x hxR).symm.trans (congrArg F hEq |>.trans (heφ i y hyR)))
  · intro i k hik
    apply Set.disjoint_left.2
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
    have hxR:=fundamentalBand_sub a b hx
    have hyR:=fundamentalBand_sub a b hy
    have hxy:=fundamentalBand_inj A ha hb hy hx ((heφ k y hyR).symm.trans (congrArg F hEq |>.trans (heφ i x hxR)))
    subst y
    exact hik (hDistinct i k x hxR hEq.symm)
  · ext z;constructor
    · intro hz
      obtain ⟨i,x,hx,rfl⟩:=mem_iUnion.1 hz
      have hxR:=fundamentalBand_sub a b hx
      exact ⟨hmφ i hxR,x,hx,(heφ i x hxR).symm⟩
    · rintro ⟨hzX,w,hw,hEq⟩
      have hwR:=fundamentalBand_sub a b hw
      obtain ⟨G,Gd,Gm,Ge,Gw⟩:=C.lift (extendedBand_open a b) (extendedBand_convex a b) hPd hP
        hwR hzX hEq.symm
      let u:J:=⟨G w₀,Gm hw₀,Ge w₀ hw₀⟩
      let i:=j.symm u
      have h0:φ i w₀=G w₀:=by rw [h0φ,show j i=u from j.apply_symm_apply u]
      have hh:=hUniq (hdφ i).continuousOn Gd.continuousOn (hmφ i) (heφ i) Ge hw₀ h0 w hwR
      rw [Gw] at hh
      exact mem_iUnion.2 ⟨i,w,hw,hh⟩

end GeneralMultibrot.ActualFiniteStripBandLifts
