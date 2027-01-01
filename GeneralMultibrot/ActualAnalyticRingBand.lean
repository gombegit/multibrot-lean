/-
True modulus of an actual canonical ring truncated at analytic
interior level curves. This is exact (t-s) times original height,
with genuine subannular restriction, deck fibers and winding.
-/
module
public import GeneralMultibrot.ActualAnalyticRingLevel
public import GeneralMultibrot.ActualAnnularMarkedInclusion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.AnnularMarking (WindingWitness)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPhysicalAnnularWidth
open GeneralMultibrot.ActualAnalyticRingLevel GeneralMultibrot.ActualAnnularMarkedInclusion
namespace GeneralMultibrot.ActualAnalyticRingBand
set_option maxHeartbeats 7000000

/-- Every actual open normalized height band carries its complete
translated cyclic covering, with exact positive winding around any
point in the original compact hole. -/
theorem actual_canonical_ring_band_chart {U K:Set ℂ} (hU:IsOpen U) (hK:IsCompact K)
    (C:RingCoordinates U K) (M:MarkedRingHeight C)
    {s t:ℝ} (hs:0≤s) (hst:s<t) (ht:t≤1):
    let X:={z:ℂ|s<M.u z∧M.u z<t}
    let h':=(t-s)*C.h
    let P':ℂ→ℂ:=fun z=>C.P (Complex.I*(z+((s*C.h:ℝ):ℂ)))
    AnnularStripCover h' X P'∧
      (∀y∈X,∃z∈verticalStrip h',P' z=y)∧
      (∀z∈verticalStrip h',∀w∈verticalStrip h',P' z=P' w→∃n:ℤ,w=z+(n:ℂ)*Complex.I)∧
      (∀a∈K,∀z∈verticalStrip h',∃L,WindingWitness (fun y:ℝ=>P' (z+(y:ℂ)*Complex.I)) a 1 L):=by
  let X:={z:ℂ|s<M.u z∧M.u z<t}
  let h:=C.h
  let h':=(t-s)*h
  let R:ℂ→ℂ:=fun z=>C.P (Complex.I*z)
  let T:ℂ→ℂ:=fun z=>z+((s*h:ℝ):ℂ)
  let T':ℂ→ℂ:=fun z=>z-((s*h:ℝ):ℂ)
  let P':ℂ→ℂ:=R∘T
  let B:={z:ℂ|s*h<z.re∧z.re<t*h}
  have hh:0<h:=C.chart.af.h_pos
  have hh':0<h':=mul_pos (sub_pos.mpr hst) hh
  have hY:IsOpen (U\K):=hU.sdiff hK.isClosed
  have hX:IsOpen X:=(isOpen_lt continuous_const M.cont).inter (isOpen_lt M.cont continuous_const)
  have hXY:X⊆U\K:=by
    intro z hz
    refine ⟨?_,?_⟩
    · by_contra hn
      exact (not_lt_of_ge ht) (M.high z hn ▸ hz.2)
    · intro hzK
      exact (not_lt_of_ge hs) (M.low z hzK ▸ hz.1)
  obtain ⟨A,hFib⟩:=canonical_vertical_chart C hU hK
  have hUph(z:ℂ)(hz:z∈verticalStrip h):M.u (R z)=z.re/h:=by
    change M.u (C.P (Complex.I*z))=z.re/h
    rw [M.strip _ (rotate_to_horizontal hz)]
    simp [mul_im,h]
  have hBsub:B⊆verticalStrip h:=by
    intro z hz
    exact ⟨(mul_nonneg hs hh.le).trans_lt hz.1,hz.2.trans_le (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hh.le])⟩
  have hPre:verticalStrip h∩R ⁻¹' X=B:=by
    ext z;constructor
    · intro hz
      have he:=hUph _ hz.1
      have h0:s<z.re/h:=he ▸ hz.2.1
      have h1:z.re/h<t:=he ▸ hz.2.2
      exact ⟨(lt_div_iff₀ hh).1 h0,(div_lt_iff₀ hh).1 h1⟩
    · intro hz
      refine ⟨hBsub hz,?_⟩
      change s<M.u (R z)∧M.u (R z)<t
      rw [hUph _ (hBsub hz)]
      exact ⟨(lt_div_iff₀ hh).2 hz.1,(div_lt_iff₀ hh).2 hz.2⟩
  have hB:IsOpen B:=(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hCov:DCov B R X:=by
    have D:= (DCov.of_cov (strip_open h) A.holo A.maps A.cover).restr hXY
    rwa [hPre] at D
  have hTm:MapsTo T (verticalStrip h') B:=by
    intro z hz
    change s*h<(T z).re∧(T z).re<t*h
    simp [T,add_re]
    constructor <;> nlinarith [hz.1,hz.2]
  have hT'm:MapsTo T' B (verticalStrip h'):=by
    intro z hz
    change 0<(T' z).re∧(T' z).re<h'
    simp [T',sub_re,h']
    constructor <;> nlinarith [hz.1,hz.2]
  have hCovT:DCov (verticalStrip h') T B:=DCov.of_inv (strip_open h') (by dsimp [T];fun_prop)
    (by dsimp [T'];fun_prop) hTm hT'm (fun z _=>by simp [T,T']) (fun z _=>by simp [T,T'])
  have hNew:=hCov.comp hB (strip_open h') hCovT
  have hPer(z:ℂ)(hz:z∈verticalStrip h'):P' (z+Complex.I)=P' z:=by
    change R (T (z+Complex.I))=R (T z)
    rw [show T (z+Complex.I)=T z+Complex.I by dsimp [T];ring]
    exact A.period _ (hBsub (hTm hz))
  refine ⟨⟨hh',hNew.maps,hNew.isCov (strip_open h') hX,hNew.diff,hNew.der,hPer⟩,?_,?_,?_⟩
  · intro y hy
    obtain ⟨w,hw,hwy⟩:=C.chart.af.surj y (hXY hy)
    have hRz: -Complex.I*w∈verticalStrip h:=rotate_to_vertical hw
    have hR':R (-Complex.I*w)=y:=by
      change C.P (Complex.I*(-Complex.I*w))=y
      rw [show Complex.I*(-Complex.I*w)=w by linear_combination (-w)*I_sq,hwy]
    have hBand:-Complex.I*w∈B:=hPre ▸ ⟨hRz,show R (-Complex.I*w)∈X by rwa [hR']⟩
    refine ⟨T' (-Complex.I*w),hT'm hBand,?_⟩
    change R (T (T' (-Complex.I*w)))=y
    simpa [T,T'] using hR'
  · intro z hz w hw he
    obtain ⟨n,hn⟩:=hFib (T z) (hBsub (hTm hz)) (T w) (hBsub (hTm hw)) he
    refine ⟨n,?_⟩
    dsimp [T] at hn
    linear_combination hn
  · intro a ha z hz
    obtain ⟨L,hL⟩:=explicit_canonical_vertical_winding C ha (hBsub (hTm hz))
    refine ⟨L,?_⟩
    have he:(fun y:ℝ=>P' (z+(y:ℂ)*Complex.I))=(fun y:ℝ=>R (T z+(y:ℂ)*Complex.I)):=by
      funext y
      dsimp [P',T];congr 1;ring
    change WindingWitness (fun y:ℝ=>P' (z+(y:ℂ)*Complex.I)) a 1 L
    rw [he]
    exact hL

/-- Exact modulus of a physical Jordan band known to be the indicated
normalized height band of the original ring. No ideal chart matching
assumed; physical winding one supplies both comparisons. -/
theorem actual_jordan_band_height {U K U' V':Set ℂ} (hU:IsOpen U)
    (hK:IsCompact K) (hKn:K.Nonempty)
    (C:RingCoordinates U K) (M:MarkedRingHeight C)
    (hU':TauCeti.IsJordanDomain U') (hV':TauCeti.IsJordanDomain V')
    (hNest:closure V'⊆U') (hKnew:K⊆closure V')
    {s t:ℝ} (hs:0≤s) (hst:s<t) (ht:t≤1)
    (hBand:U'\closure V'={z:ℂ|s<M.u z∧M.u z<t}):
    jordanRingHeight hU' hV' hNest=(t-s)*C.h:=by
  obtain ⟨A,hAs,hAf,hAw⟩:=actual_canonical_ring_band_chart hU hK C M hs hst ht
  rw [←hBand] at A hAs
  let C':=Classical.choice (actual_jordan_ring_coordinates_exists hU' hV' hNest)
  obtain ⟨Q,B,hBs,hBf,hBw⟩:=C'.vertical_view hU'.isOpen hV'.isCompact_closure
  obtain ⟨a,ha⟩:=hKn
  have hnew:=hKnew ha
  have hnot:a∉U'\closure V':=fun hz=>hz.2 hnew
  have h1:=actual_marked_annular_inclusion_height A B subset_rfl hAf hBs hBf hnot
    (hAw a ha) (hBw a hnew)
  have h2:=actual_marked_annular_inclusion_height B A subset_rfl hBf hAs hAf hnot
    (hBw a hnew) (hAw a ha)
  exact le_antisymm h2 h1

/-- Two analytic interior levels of the actual annulus. -/
theorem actual_analytic_level_band_height {U K:Set ℂ} (hU:IsOpen U) (hUb:IsBounded U)
    (hK:IsCompact K) (hKn:K.Nonempty) (C:RingCoordinates U K) (M:MarkedRingHeight C)
    {s t:ℝ} (hs:0<s) (hst:s<t) (ht:t<1):
    ∃(hA:TauCeti.IsJordanDomain (levelInside M s))(hB:TauCeti.IsJordanDomain (levelInside M t))
      (hn:closure (levelInside M s)⊆levelInside M t),
      jordanRingHeight hB hA hn=(t-s)*C.h:=by
  obtain ⟨hA,hClA,hFrA,hKA,hAU⟩:=actual_level_inside_jordan hU hUb C M hs (hst.trans ht)
  obtain ⟨hB,hClB,hFrB,hKB,hBU⟩:=actual_level_inside_jordan hU hUb C M (hs.trans hst) ht
  have hn:closure (levelInside M s)⊆levelInside M t:=by
    rw [hClA]
    exact fun z hz=>hz.trans_lt hst
  have hBand:levelInside M t\closure (levelInside M s)={z:ℂ|s<M.u z∧M.u z<t}:=by
    rw [hClA]
    ext z
    change (M.u z<t∧¬M.u z≤s)↔s<M.u z∧M.u z<t
    rw [not_le,and_comm]
  exact ⟨hA,hB,hn,actual_jordan_band_height hU hK hKn C M hB hA hn
    (hKA.trans subset_closure) hs.le hst ht.le hBand⟩

end GeneralMultibrot.ActualAnalyticRingBand
