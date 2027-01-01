/-
Unrestricted planar Jordan-disk QA reduces to its analytic-boundary
case with the exact same smallness threshold and stated constant.
Actual analytic level cutoffs have exact physical modulus, retain
all compact nesting/disjointness, and strict margins come from a
finite maximum of the pre-existing target moduli. This is not
the analytic-boundary QA inequality itself.
-/
module
public import GeneralMultibrot.ActualAnalyticRingBand
public import GeneralMultibrot.ActualHarmonicContourContacts
public import GeneralMultibrot.ActualKLConditionalBounds

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Finset
open GeneralMultibrot GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnnularMarkedInclusion GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualAnalyticRingBand GeneralMultibrot.ActualHarmonicContourContacts
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualKLConditionalBounds
namespace GeneralMultibrot.ActualAnalyticBoundaryQAReduction
set_option maxHeartbeats 8000000

def AnalyticJordanDomain (U:Set ℂ):Prop:=
  TauCeti.IsJordanDomain U∧∃curve:ℝ→ℂ,AnalyticContour curve∧curve '' Icc 0 1=frontier U

theorem analytic_level_domain {U K:Set ℂ} (hU:IsOpen U) (hUb:Bornology.IsBounded U)
    (C:RingCoordinates U K) (M:MarkedRingHeight C) {t:ℝ} (ht:0<t) (ht1:t<1):
    AnalyticJordanDomain (levelInside M t):=by
  obtain ⟨hJ,_,hFr,_,_⟩:=actual_level_inside_jordan hU hUb C M ht ht1
  obtain ⟨_,_,_,_,_,hIm,_⟩:=actual_level_curve_geometry C M ht ht1
  exact ⟨hJ,levelCurve C t,actual_level_is_analytic_contour C M ht ht1,hIm.trans hFr.symm⟩

/-- Actual analytic outer approximation with exact retained
fraction of the original physical ring height. -/
theorem actual_analytic_outer_cutoff {U V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hV:TauCeti.IsJordanDomain V) (hn:closure V⊆U) {t:ℝ} (ht:0<t) (ht1:t<1):
    ∃W:Set ℂ,AnalyticJordanDomain W∧closure V⊆W∧closure W⊆U∧
      physicalMod W V=t*physicalMod U V:=by
  let C:=Classical.choice (actual_jordan_ring_coordinates_exists hU hV hn)
  obtain ⟨M⟩:=marked_ring_height_exists hU.isOpen hV.isCompact_closure hn C
  let W:=levelInside M t
  obtain ⟨hW,hClW,hFr,hVW,hWU⟩:=actual_level_inside_jordan hU.isOpen hU.isBounded C M ht ht1
  have hBand:W\closure V={z:ℂ|0<M.u z∧M.u z<t}:=by
    ext z;constructor
    · intro hz
      exact ⟨(M.middle z ⟨hWU (subset_closure hz.1),hz.2⟩).1,hz.1⟩
    · intro hz
      exact ⟨hz.2,fun hb=>by have:=hz.1;rw [M.low z hb] at this;exact (lt_irrefl 0) this⟩
  have hh:=actual_jordan_band_height hU.isOpen hV.isCompact_closure hV.nonempty.closure C M
    hW hV hVW subset_rfl (show (0:ℝ)≤0 from le_rfl) ht ht1.le hBand
  refine ⟨W,analytic_level_domain hU.isOpen hU.isBounded C M ht ht1,hVW,hWU,?_⟩
  rw [physicalMod_eq hW hV hVW,physicalMod_eq hU hV hn]
  rw [hh,sub_zero]
  rfl

/-- Shrink a buffer outer disk and enlarge its hole by two genuine
analytic level cutoffs, retaining any prescribed fraction α<1 of
the original entire collar modulus. -/
theorem actual_analytic_collar_cutoff {U V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hV:TauCeti.IsJordanDomain V) (hn:closure V⊆U) {alpha:ℝ} (ha:0<alpha) (ha1:alpha<1):
    ∃O I:Set ℂ,AnalyticJordanDomain O∧AnalyticJordanDomain I∧
      closure V⊆I∧closure I⊆O∧closure O⊆U∧
      physicalMod O I=alpha*physicalMod U V:=by
  let C:=Classical.choice (actual_jordan_ring_coordinates_exists hU hV hn)
  obtain ⟨M⟩:=marked_ring_height_exists hU.isOpen hV.isCompact_closure hn C
  let s:ℝ:=(1-alpha)/2
  let t:ℝ:=(1+alpha)/2
  have hs:0<s:=by dsimp [s];linarith
  have ht:t<1:=by dsimp [t];linarith
  have hst:s<t:=by dsimp [s,t];linarith
  let O:=levelInside M t
  let I:=levelInside M s
  obtain ⟨hI,hO,hIO,hBand⟩:=actual_analytic_level_band_height hU.isOpen hU.isBounded
    hV.isCompact_closure hV.nonempty.closure C M hs hst ht
  have hVI:closure V⊆I:=(actual_level_inside_jordan hU.isOpen hU.isBounded C M hs (hst.trans ht)).2.2.2.1
  have hOU:closure O⊆U:=(actual_level_inside_jordan hU.isOpen hU.isBounded C M (hs.trans hst) ht).2.2.2.2
  refine ⟨O,I,analytic_level_domain hU.isOpen hU.isBounded C M (hs.trans hst) ht,
    analytic_level_domain hU.isOpen hU.isBounded C M hs (hst.trans ht),hVI,hIO,hOU,?_⟩
  rw [physicalMod_eq hO hI hIO,physicalMod_eq hU hV hn,hBand,show t-s=alpha by dsimp [t,s];ring]
  rfl

/-- The only planar analytic QA input still needed is the case
of analytic outer and island/buffer boundaries; the auxiliary
filled neighborhood W may remain any true Jordan disk. -/
def AnalyticQuasiAdditivityLaw : Prop:=
  ∀(eta:ℝ),0<eta→∀M:ℕ,0<M→∃delta0:ℝ,0<delta0∧
    ∀(V W:Set ℂ)(I O:ℕ→Set ℂ)(J:Finset ℕ)(delta:ℝ),
      AnalyticJordanDomain V→TauCeti.IsJordanDomain W→closure W⊆V→
      0<J.card→J.card≤M→0<delta→delta<delta0→
      (∀j∈J,RingTriple W (O j) (I j)∧AnalyticJordanDomain (O j)∧AnalyticJordanDomain (I j)∧
        physicalMod V (I j)<delta∧eta*delta<physicalMod (O j) (I j))→
      (∀i∈J,∀j∈J,i≠j→Disjoint (closure (O i)) (closure (O j)))→
      physicalMod V W<(2/eta)*delta/(J.card:ℝ)

/-- Full strict planar QA from its analytic-boundary case. No
unverified continuity of modulus: the analytic cutoff fractions
are exact, and all other comparisons use actual marked inclusion. -/
theorem actual_planar_QA_from_analytic_boundary (hLaw:AnalyticQuasiAdditivityLaw):QuasiAdditivityLaw:=by
  intro eta he M hM
  obtain ⟨delta0,hd0,hQ⟩:=hLaw eta he M hM
  refine ⟨delta0,hd0,?_⟩
  intro V W I O J delta hV hW hNest hJn hJM hd hddd hGeo hDis
  obtain ⟨jmax,hjmax,hMax⟩:=J.exists_max_image (fun i=>physicalMod V (I i)) (Finset.card_pos.1 hJn)
  have hMaxlt:physicalMod V (I jmax)<delta:=(hGeo jmax hjmax).2.1
  let delta':ℝ:=(max 0 (physicalMod V (I jmax))+delta)/2
  have hd':0<delta':=by dsimp [delta'];nlinarith [le_max_left 0 (physicalMod V (I jmax))]
  have hd'lt:delta'<delta:=by
    dsimp [delta']
    linarith [max_lt_iff.2 ⟨hd,hMaxlt⟩]
  have hTarget(j:ℕ)(hj:j∈J):physicalMod V (I j)<delta':=by
    have hle:=hMax j hj
    dsimp [delta']
    linarith [le_max_right 0 (physicalMod V (I jmax)),max_lt_iff.2 ⟨hd,hMaxlt⟩]
  have ex(j:ℕ)(hj:j∈J):∃O' I':Set ℂ,AnalyticJordanDomain O'∧AnalyticJordanDomain I'∧
      closure (I j)⊆I'∧closure I'⊆O'∧closure O'⊆O j∧eta*delta'<physicalMod O' I':=by
    obtain ⟨⟨_,hOj,hIj,hINest,_⟩,_,hCollar⟩:=hGeo j hj
    let μ:=physicalMod (O j) (I j)
    have hm:0<μ:=physicalMod_pos hOj hIj hINest
    have hc:eta*delta'<μ:=(mul_lt_mul_of_pos_left hd'lt he).trans hCollar
    let alpha:ℝ:=(eta*delta'/μ+1)/2
    have ha:0<alpha:=by dsimp [alpha];positivity
    have ha1:alpha<1:=by dsimp [alpha];linarith [(div_lt_one hm).2 hc]
    obtain ⟨O',I',hO',hI',hII,hIO,hOO,hMod⟩:=actual_analytic_collar_cutoff hOj hIj hINest ha ha1
    refine ⟨O',I',hO',hI',hII,hIO,hOO,?_⟩
    rw [hMod]
    change eta*delta'<alpha*μ
    have haμ:alpha*μ=(eta*delta'+μ)/2:=by dsimp [alpha];field_simp [hm.ne']
    rw [haμ]
    linarith
  classical
  choose O' I' hO' hI' hII hIO hOO hColl using ex
  let Onew:ℕ→Set ℂ:=fun j=>if hj:j∈J then O' j hj else ∅
  let Inew:ℕ→Set ℂ:=fun j=>if hj:j∈J then I' j hj else ∅
  have hnO(j:ℕ)(hj:j∈J):Onew j=O' j hj:=dif_pos hj
  have hnI(j:ℕ)(hj:j∈J):Inew j=I' j hj:=dif_pos hj
  let μ:=physicalMod V W
  let C0:ℝ:=(2/eta)*delta/(J.card:ℝ)
  let C1:ℝ:=(2/eta)*delta'/(J.card:ℝ)
  have hJr:0<(J.card:ℝ):=by exact_mod_cast hJn
  have hC1:0<C1:=by dsimp [C1];positivity
  have hLt:C1<C0:=by
    apply (div_lt_div_iff_of_pos_right hJr).2
    exact mul_lt_mul_of_pos_left hd'lt (by positivity)
  change μ<C0
  by_contra! hBad
  have hμ:0<μ:=hC1.trans (hLt.trans_le hBad)
  have hCμ:C1<μ:=hLt.trans_le hBad
  let t:ℝ:=(C1/μ+1)/2
  have ht:0<t:=by dsimp [t];positivity
  have ht1:t<1:=by dsimp [t];linarith [(div_lt_one hμ).2 hCμ]
  have htμ:C1<t*μ:=by
    have hEq:t*μ=(C1+μ)/2:=by dsimp [t];field_simp [hμ.ne']
    rw [hEq];linarith
  obtain ⟨V',hV',hWV',hV'V,hMod⟩:=actual_analytic_outer_cutoff hV hW hNest ht ht1
  have hTerms(i:ℕ)(hi:i∈J):RingTriple W (Onew i) (Inew i)∧AnalyticJordanDomain (Onew i)∧
      AnalyticJordanDomain (Inew i)∧physicalMod V' (Inew i)<delta'∧eta*delta'<physicalMod (Onew i) (Inew i):=by
    obtain ⟨⟨_,hOi,hIi,hINest,hONest⟩,_,_⟩:=hGeo i hi
    rw [hnO i hi,hnI i hi]
    have hOW:closure (O' i hi)⊆W:=(hOO i hi).trans (subset_closure.trans hONest)
    have hIW':closure (I' i hi)⊆V':=(hIO i hi).trans (subset_closure.trans (hOW.trans (subset_closure.trans hWV')))
    have hOldI':closure (I i)⊆V':=(hII i hi).trans (subset_closure.trans hIW')
    have hM1:=actual_jordan_ring_inner_mono hV'.1 hIi (hI' i hi).1 hOldI' hIW'
      ((hII i hi).trans subset_closure)
    have hM2:=physicalMod_outer_mono hV'.1 hV hIi hOldI' (subset_closure.trans hV'V)
    have hM1':physicalMod V' (I' i hi)≤physicalMod V' (I i):=by
      rwa [physicalMod_eq hV'.1 (hI' i hi).1 hIW',physicalMod_eq hV'.1 hIi hOldI']
    exact ⟨⟨hW,(hO' i hi).1,(hI' i hi).1,hIO i hi,hOW⟩,hO' i hi,hI' i hi,
      hM1'.trans_lt (hM2.trans_lt (hTarget i hi)),hColl i hi⟩
  have hDis':∀i∈J,∀j∈J,i≠j→Disjoint (closure (Onew i)) (closure (Onew j)):=by
    intro i hi j hj hne
    rw [hnO i hi,hnO j hj]
    exact (hDis i hi j hj hne).mono ((hOO i hi).trans subset_closure) ((hOO j hj).trans subset_closure)
  have hConclusion:=hQ V' W Inew Onew J delta' hV' hW hWV' hJn hJM hd' (hd'lt.trans hddd) hTerms hDis'
  change physicalMod V' W<C1 at hConclusion
  rw [hMod] at hConclusion
  exact (not_lt_of_gt htμ) hConclusion

end GeneralMultibrot.ActualAnalyticBoundaryQAReduction
