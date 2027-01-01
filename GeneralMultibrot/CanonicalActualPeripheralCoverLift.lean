/-
Private general-degree Multibrot. True peripheral lift of an analytic
cover between marked physical domains. The global universal-strip
equivalence is chosen in the actual target end. Connectedness and
the exact low-fiber relation force this entire low collar to stay in
its marked lift, and no fictitious period factor enters the deck.
-/
module
public import GeneralMultibrot.CanonicalActualCoverEquivalence
public import GeneralMultibrot.CanonicalUniversalEnd
public import GeneralMultibrot.BoundedCoverWidth

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip meanReal mean_real_shift mean_real_bounds mean_real_integrable)
set_option maxHeartbeats 1800000

/-- Actual continuous physical map of a source compact hole into its
target hole automatically transports the full low-end filter. -/
theorem actual_physical_cover_end_approach {K K' Y : Set ℂ} {P F : ℂ→ℂ} {h : ℝ}
    (A : AF Y (𝓝ˢ K) P h) (Fc : Continuous F) (FK : MapsTo F K K') :
    ∀ O∈𝓝ˢ K',∃ δ>0,∀ z∈S h,z.im<δ→F (P z)∈O := by
  intro O hO
  let V := F⁻¹' interior O
  have hV : IsOpen V := isOpen_interior.preimage Fc
  have hKV : K⊆V := fun x hx=>mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO (F x) (FK hx))
  obtain ⟨δ,hδ,hLow⟩ := A.low V (hV.mem_nhdsSet.mpr hKV)
  exact ⟨δ,hδ,fun z hz hzi=>interior_subset (hLow z hz hzi)⟩

/-- A nonzero deck translation for a true analytic strip map that
uniformly preserves the low end is positive. The averaged real-part
identity proves the sign directly, with no presumed orientation. -/
theorem actual_low_strip_degree_positive {h k : ℝ} (hh : 0<h) {e : ℤ}
    {g : ℂ→ℂ} (hne : e≠0) (gd : DifferentiableOn ℂ g (verticalStrip h))
    (gm : MapsTo g (verticalStrip h) (verticalStrip k))
    (gper : ∀ s∈verticalStrip h,g (s+I)=g s+(e:ℂ)*I)
    (glow : ∀ ε>0,∃ δ>0,∀ s∈verticalStrip h,s.re<δ→(g s).re<ε) :
    0<e := by
  by_contra! he
  have he' : (e:ℝ)<0 := by exact_mod_cast lt_of_le_of_ne he hne
  let x := h/2
  let ε := -(e:ℝ)*x/4
  have hx0 : 0<x := half_pos hh
  have hx : x∈Ioo 0 h := ⟨hx0,half_lt_self hh⟩
  have hε : 0<ε := div_pos (mul_pos (neg_pos.mpr he') hx0) (by norm_num)
  obtain ⟨δ,hδ,hLow⟩ := glow ε hε
  let y := min δ x/2
  have hy0 : 0<y := half_pos (lt_min hδ hx0)
  have hyδ : y<δ := (half_lt_self (lt_min hδ hx0)).trans_le (min_le_left _ _)
  have hyx : y≤x/2 := by dsimp [y];linarith [min_le_right δ x]
  have hy : y∈Ioo 0 h := ⟨hy0,by linarith [hx.2]⟩
  have hMeanY : meanReal g y≤ε := by
    have h := intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1)
      (μ:=MeasureTheory.volume) zero_le_one (mean_real_integrable gd hy)
      (intervalIntegrable_const (c:=ε)) (fun t _=>
        (hLow ((y:ℂ)+t*I) (by simpa [verticalStrip] using hy) (by simpa using hyδ)).le)
    simpa [meanReal] using h
  have hMeanX := (mean_real_bounds gd gm hx).1
  have hper : ∀ s∈verticalStrip h,g (s+I)=g s+(((e:ℝ):ℂ))*I := by
    intro s hs
    push_cast
    exact gper s hs
  have hEq := mean_real_shift gd hper hy hx
  have hk := mul_le_mul_of_nonpos_left (show x/2≤x-y by linarith) he'.le
  dsimp [ε] at hMeanY
  nlinarith

/-- Genuine cover lift. It is selected at the actual mapped low
physical source point; therefore it preserves the designated target
low end uniformly, and the global deck index is a positive integer.
The degree itself is subsequently read from the true physical local
covering multiplicity, not from global cycle length. -/
theorem actual_cover_low_peripheral_equiv {Y Y' : Set ℂ} {N N' : Filter ℂ}
    {P Q F θ : ℂ→ℂ} {h k : ℝ}
    (A : AF Y N P h) (B : UniversalEnd Y' N' θ Q k)
    (hY : IsOpen Y) (Fd : DifferentiableOn ℂ F Y)
    (Fder : ∀ z∈Y,deriv F z≠0) (Fm : MapsTo F Y Y') (Fc : IsCoveringMap Fm.restrict)
    (hEnd : ∀ O∈N',∃ δ>0,∀ z∈S h,z.im<δ→F (P z)∈O) :
    ∃ T R : ℂ→ℂ,∃ e : ℤ,0<e∧
      DifferentiableOn ℂ T (S h)∧DifferentiableOn ℂ R (S k)∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧
      (∀ z∈S h,Q (T z)=F (P z))∧(∀ z∈S k,F (P (R z))=Q z)∧
      (∀ z∈S h,R (T z)=z)∧(∀ z∈S k,T (R z)=z)∧
      (∀ z∈S h,T (z+1)=T z+e)∧
      (∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T z).im<ε) := by
  obtain ⟨ε,hε,hInj⟩ := B.af.inj
  let r := min ε k/2
  have hr : 0<r := half_pos (lt_min hε B.af.h_pos)
  have hrε : r<ε := (half_lt_self (lt_min hε B.af.h_pos)).trans_le (min_le_left _ _)
  have hrk : r<k := (half_lt_self (lt_min hε B.af.h_pos)).trans_le (min_le_right _ _)
  obtain ⟨O,hO,hOlow⟩ := B.onto (r/2) (half_pos hr)
  obtain ⟨δ,hδ,hFnear⟩ := hEnd O hO
  let τ := min δ h/2
  have hτ : 0<τ := half_pos (lt_min hδ A.h_pos)
  have hτδ : τ<δ := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_left _ _)
  have hτh : τ<h := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_right _ _)
  let a : ℂ := (τ/2:ℝ)*I
  have haτ : a∈S τ := by simp [a,S,hτ]
  have hτsub : S τ⊆S h := fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  have ha : a∈S h := hτsub haτ
  have hF : ∀ z∈S τ,∃ b∈S (min (r/2) k),Q b=F (P z) := fun z hz=>
    hOlow ⟨hFnear z (hτsub hz) (hz.2.trans hτδ),Fm (A.maps (hτsub hz))⟩
  obtain ⟨b,hb,hQb⟩ := hF a haτ
  have hb' : b∈S k := ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩
  have hbLow : b.im<r/2 := hb.2.trans_le (min_le_left _ _)
  obtain ⟨T,R,Td,Rd,Tm,Rm,Te,Re,hRT,hTR,Ta,Rb⟩ :=
    actual_cover_universal_strips_equiv A B.af hY Fd Fder Fm Fc ha hb' hQb
  have hSmall : ∀ z∈S τ,(T z).im<r := by
    intro z hz
    by_contra! hz'
    have hCont : ContinuousOn (fun w=>(T w).im) (S τ) :=
      continuous_im.comp_continuousOn (Td.continuousOn.mono hτsub)
    obtain ⟨w,hw,hwr⟩ := (convex_S τ).isPreconnected.intermediate_value haτ hz hCont
      (show r∈Icc (T a).im (T z).im from ⟨by rw [Ta];linarith, hz'⟩)
    change (T w).im=r at hwr
    obtain ⟨v,hv,hvQ⟩ := hF w hw
    obtain ⟨n,hn⟩ := hInj (T w) (Tm (hτsub hw)) v ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
      (by rw [hwr];exact hrε) (lt_trans (hv.2.trans_le (min_le_left _ _)) (lt_trans (half_lt_self hr) hrε))
      ((Te _ (hτsub hw)).trans hvQ.symm)
    have he := congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rw [hwr] at he
    linarith [hv.2.trans_le (min_le_left (r/2) k)]
  have hLow : ∀ η>0,∃ δ'>0,∀ z∈S h,z.im<δ'→(T z).im<η := by
    intro η hη
    obtain ⟨O',hO',hO'low⟩ := B.onto (min η (r/2)) (lt_min hη (half_pos hr))
    obtain ⟨δ',hδ',hFnear'⟩ := hEnd O' hO'
    refine ⟨min δ' τ,lt_min hδ' hτ,?_⟩
    intro z hz hzi
    have hzτ : z∈S τ := ⟨hz.1,hzi.trans_le (min_le_right _ _)⟩
    obtain ⟨v,hv,hvQ⟩ := hO'low ⟨hFnear' _ hz (hzi.trans_le (min_le_left _ _)),Fm (A.maps hz)⟩
    have hvk : v∈S k := ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
    have hvη : v.im<η := hv.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hvε : v.im<ε :=
      hv.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)) |>.trans ((half_lt_self hr).trans hrε)
    obtain ⟨n,hn⟩ := hInj (T z) (Tm hz) v hvk ((hSmall _ hzτ).trans hrε) hvε
      ((Te _ hz).trans hvQ.symm)
    have he := congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rwa [←he]
  have ha1 : a+1∈S τ := by simpa using CanonicalIdeal.add_mem haτ 1
  have hQ : Q (T a)=Q (T (a+1)) := by
    rw [Te _ ha,Te _ (hτsub ha1),A.period _ ha]
  obtain ⟨e,he⟩ := hInj (T a) (Tm ha) (T (a+1)) (Tm (hτsub ha1))
    ((hSmall _ haτ).trans hrε) ((hSmall _ ha1).trans hrε) hQ
  have hperiod : ∀ z∈S h,T (z+1)=T z+e := B.af.uniq (convex_S h).isPreconnected
    (Td.continuousOn.comp (by fun_prop) (fun z hz=>by simpa using CanonicalIdeal.add_mem hz 1))
    (Td.continuousOn.add continuousOn_const)
    (fun z hz=>Tm (by simpa using CanonicalIdeal.add_mem hz 1))
    (fun z hz=>by
      rw [B.af.per (Tm hz) e,Te _ hz,Te _ (by simpa using CanonicalIdeal.add_mem hz 1),A.period _ hz])
    ha he
  have hne : e≠0 := by
    intro hzero
    have he' := hperiod a ha
    rw [hzero,Int.cast_zero,add_zero] at he'
    have hEq := congrArg R he'
    rw [hRT _ (hτsub ha1),hRT _ ha] at hEq
    have hRe := congrArg Complex.re hEq
    simp at hRe
  have hneg : ∀ z∈S h,T (z-1)=T z-e := by
    intro z hz
    have h := hperiod (z-1) (by simpa [sub_eq_add_neg] using CanonicalIdeal.add_mem hz (-1:ℤ))
    rw [sub_add_cancel] at h
    linear_combination -h
  let g : ℂ→ℂ := fun s=>-I*T (I*s)
  have hsm : MapsTo (fun s=>I*s) (verticalStrip h) (S h) := by
    intro s hs
    simpa [verticalStrip,S] using hs
  have gd : DifferentiableOn ℂ g (verticalStrip h) :=
    (Td.comp (by fun_prop) hsm).const_mul _
  have gm : MapsTo g (verticalStrip h) (verticalStrip k) := fun s hs=>by
    simpa [g,verticalStrip,S] using Tm (hsm hs)
  have gp : ∀ s∈verticalStrip h,g (s+I)=g s+(e:ℂ)*I := by
    intro s hs
    dsimp [g]
    rw [show I*(s+I)=I*s-1 by linear_combination I_sq,hneg _ (hsm hs)]
    ring
  have glow : ∀ η>0,∃ δ>0,∀ s∈verticalStrip h,s.re<δ→(g s).re<η := by
    intro η hη
    obtain ⟨δ,hδ,hc⟩ := hLow η hη
    exact ⟨δ,hδ,fun s hs hsi=>by simpa [g] using hc _ (hsm hs) (by simpa using hsi)⟩
  exact ⟨T,R,e,actual_low_strip_degree_positive A.h_pos hne gd gm gp glow,
    Td,Rd,Tm,Rm,Te,Re,hRT,hTR,hperiod,hLow⟩

end GeneralMultibrot.CanonicalFullContinuum
