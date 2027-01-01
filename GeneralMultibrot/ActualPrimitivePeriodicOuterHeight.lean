/- Actual analytic periodic-strip lower height, factored from checkpoint
independent of any polynomial Green collar. -/
module
public import GeneralMultibrot.ActualLowEndLiftDeck
public import GeneralMultibrot.ActualLowEndPositiveDeck
public import GeneralMultibrot.PrimitivePeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.PrimitivePeripheralWidth GeneralMultibrot.ActualLowEndPositiveDeck
namespace GeneralMultibrot.ActualPrimitivePeriodicOuterHeight
set_option autoImplicit false
set_option maxHeartbeats 3200000
/-- An actual infinite periodic physical strip approaching the marked
end supplies a lower bound on the corresponding canonical height. -/
theorem actual_periodic_strip_lower_height {Y:Set ℂ}{N:Filter ℂ}{F Q:ℂ→ℂ}{h k:ℝ}
    (hh:0<h)(B:AF Y N Q k)
    (Bonto:∀t>0,∃O∈N,O∩Y⊆Q '' S (min t k))
    (Fd:DifferentiableOn ℂ F (S h))(Fm:MapsTo F (S h) Y)
    (Fp:∀z∈S h,F (z+1)=F z)
    (hEnd:∀O∈N,∃δ>0,∀z∈S h,z.im<δ→F z∈O):h≤k:=by
  obtain ⟨ε,hε,hInj⟩ := B.inj
  let r := min ε k/2
  have hr : 0<r := half_pos (lt_min hε B.h_pos)
  have hrε : r<ε := (half_lt_self (lt_min hε B.h_pos)).trans_le (min_le_left _ _)
  have hrk : r<k := (half_lt_self (lt_min hε B.h_pos)).trans_le (min_le_right _ _)
  obtain ⟨O,hO,hOlow⟩ := Bonto (r/2) (half_pos hr)
  obtain ⟨δ,hδ,hFnear⟩ := hEnd O hO
  let τ := min δ h/2
  have hτ : 0<τ := half_pos (lt_min hδ hh)
  have hτδ : τ<δ := (half_lt_self (lt_min hδ hh)).trans_le (min_le_left _ _)
  have hτh : τ<h := (half_lt_self (lt_min hδ hh)).trans_le (min_le_right _ _)
  let a : ℂ := (τ/2:ℝ)*I
  have haτ : a∈S τ := by simp [a,S,hτ]
  have hτsub : S τ⊆S h := fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  have ha : a∈S h := hτsub haτ
  have hF : ∀ z∈S τ,∃ b∈S (min (r/2) k),Q b=F z := fun z hz=>
    hOlow ⟨hFnear z (hτsub hz) (hz.2.trans hτδ),Fm (hτsub hz)⟩
  obtain ⟨b,hb,hQb⟩ := hF a haτ
  have hb' : b∈S k := ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩
  have hbLow : b.im<r/2 := hb.2.trans_le (min_le_left _ _)
  obtain ⟨T,Td,Tm,Te₀,Ta⟩:=B.lift (S h) (isOpen_S h) (convex_S h)
    F Fd Fm a ha b hb' hQb
  have Te:∀z∈S h,Q (T z)=F z:=Te₀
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
    obtain ⟨O',hO',hO'low⟩ := Bonto (min η (r/2)) (lt_min hη (half_pos hr))
    obtain ⟨δ',hδ',hFnear'⟩ := hEnd O' hO'
    refine ⟨min δ' τ,lt_min hδ' hτ,?_⟩
    intro z hz hzi
    have hzτ : z∈S τ := ⟨hz.1,hzi.trans_le (min_le_right _ _)⟩
    obtain ⟨v,hv,hvQ⟩ := hO'low ⟨hFnear' _ hz (hzi.trans_le (min_le_left _ _)),Fm hz⟩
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
    rw [Te _ ha,Te _ (hτsub ha1),Fp _ ha]
  obtain ⟨e,he⟩ := hInj (T a) (Tm ha) (T (a+1)) (Tm (hτsub ha1))
    ((hSmall _ haτ).trans hrε) ((hSmall _ ha1).trans hrε) hQ
  have hperiod : ∀ z∈S h,T (z+1)=T z+e := B.uniq (convex_S h).isPreconnected
    (Td.continuousOn.comp (by fun_prop) (fun z hz=>by simpa using CanonicalIdeal.add_mem hz 1))
    (Td.continuousOn.add continuousOn_const)
    (fun z hz=>Tm (by simpa using CanonicalIdeal.add_mem hz 1))
    (fun z hz=>by
      rw [B.per (Tm hz) e,Te _ hz,Te _ (by simpa using CanonicalIdeal.add_mem hz 1),Fp _ hz])
    ha he
  have hePos:=actual_horizontal_lower_positive_deck hh Td Tm hperiod hLow
  have hd:=horizontal_degree_bound hh hePos Td Tm hperiod
  have heReal:1≤(e:ℝ):=by exact_mod_cast (show 1≤e by omega)
  exact (by simpa using mul_le_mul_of_nonneg_right heReal hh.le : h≤(e:ℝ)*h).trans hd



end GeneralMultibrot.ActualPrimitivePeriodicOuterHeight
