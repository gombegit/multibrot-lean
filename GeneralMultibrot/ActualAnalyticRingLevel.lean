/-
Actual analytic Jordan exhaustion of any genuine canonical ring.
Every interior height level is a physically embedded regular
closed analytic contour; its inside is exactly the strict sublevel
and its filled hull is the nonstrict sublevel, with no LC premise.
-/
module
public import GeneralMultibrot.ActualPhysicalAnnularWidth
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal (AF add_mem)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularHeightCoordinate
namespace GeneralMultibrot.ActualAnalyticRingLevel
set_option maxHeartbeats 6000000

structure MarkedRingHeight {U K:Set ℂ} (C:RingCoordinates U K) where
  u:ℂ→ℝ
  cont:Continuous u
  low:∀z∈K,u z=0
  high:∀z∉U,u z=1
  middle:∀z∈U\K,0<u z∧u z<1
  strip:∀z∈S C.h,u (C.P z)=z.im/C.h

theorem marked_ring_height_exists {U K:Set ℂ} (hU:IsOpen U) (hK:IsCompact K)
    (hKU:K⊆U) (C:RingCoordinates U K):Nonempty (MarkedRingHeight C):=by
  obtain ⟨u,uc,uK,uOut,uY,uP,_⟩:=actual_canonical_ring_height_function hU hK hKU C
  exact ⟨⟨u,uc,uK,uOut,uY,uP⟩⟩

def levelInside {U K:Set ℂ} {C:RingCoordinates U K} (M:MarkedRingHeight C) (s:ℝ):Set ℂ:=
  {z|M.u z<s}
def levelCurve {U K:Set ℂ} (C:RingCoordinates U K) (s:ℝ):ℝ→ℂ:=
  fun t=>C.P ((t:ℂ)+((s*C.h:ℝ):ℂ)*Complex.I)

theorem actual_level_curve_geometry {U K:Set ℂ} (C:RingCoordinates U K)
    (M:MarkedRingHeight C) {s:ℝ} (hs:0<s) (hs1:s<1):
    let curve:=levelCurve C s
    Continuous curve∧Differentiable ℝ curve∧(∀t:ℝ,deriv curve t≠0)∧
      (∀t:ℝ,curve (t+1)=curve t)∧InjOn curve (Ico 0 1)∧
      curve '' Icc 0 1={z:ℂ|M.u z=s}∧TauCeti.IsJordanCurve {z:ℂ|M.u z=s}:=by
  let curve:=levelCurve C s
  let γ:ℝ→ℂ:=fun t=>(t:ℂ)+((s*C.h:ℝ):ℂ)*Complex.I
  have hh:=C.chart.af.h_pos
  have hγ(t:ℝ):γ t∈S C.h:=by
    change 0<(γ t).im∧(γ t).im<C.h
    have h0:0<s*C.h:=mul_pos hs hh
    have h1:s*C.h<C.h:=by nlinarith [mul_pos hh (sub_pos.mpr hs1)]
    simpa [γ] using And.intro h0 h1
  have hD:=C.chart.af.diff
  have hd(t:ℝ):HasDerivAt γ 1 t:=by
    convert Complex.ofRealCLM.hasFDerivAt.hasDerivAt.add_const (((s*C.h:ℝ):ℂ)*Complex.I) using 1
    <;> rfl
  have hcurved:Differentiable ℝ curve:=fun t=>
    ((hD.differentiableAt ((isOpen_S _).mem_nhds (hγ t))).hasDerivAt.scomp t (hd t)).differentiableAt
  have hNe(t:ℝ):deriv curve t≠0:=by
    have hder:=((hD.differentiableAt ((isOpen_S _).mem_nhds (hγ t))).hasDerivAt.scomp t (hd t)).deriv
    change deriv (C.P∘γ) t≠0
    rw [hder,one_smul]
    exact C.chart.af.deriv_ne _ (hγ t)
  have hPer(t:ℝ):curve (t+1)=curve t:=by
    change C.P (γ (t+1))=C.P (γ t)
    rw [show γ (t+1)=γ t+1 by simp [γ];ring]
    exact C.chart.af.period _ (hγ t)
  have hInj:InjOn curve (Ico 0 1):=by
    intro t ht v hv he
    obtain ⟨n,hn⟩:=C.fibers _ (hγ t) _ (hγ v) he
    have hr:v=t+(n:ℝ):=by simpa [γ,add_re,mul_re] using congrArg Complex.re hn
    have hn1:(-1:ℤ)<n:=by exact_mod_cast (show -(1:ℝ)<(n:ℝ) by linarith [ht.1,ht.2,hv.1,hv.2])
    have hn2:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [ht.1,ht.2,hv.1,hv.2])
    have hn0:n=0:=by omega
    simpa [hn0] using hr.symm
  have hLevel:curve '' Icc 0 1={z:ℂ|M.u z=s}:=by
    ext z;constructor
    · rintro ⟨t,ht,rfl⟩
      change M.u (C.P (γ t))=s
      rw [M.strip _ (hγ t)]
      simpa [γ] using mul_div_cancel_right₀ s hh.ne'
    · intro hz
      change M.u z=s at hz
      have hzU:z∈U:=by
        by_contra hn
        rw [M.high z hn] at hz
        linarith
      have hzK:z∉K:=by
        intro h
        rw [M.low z h] at hz
        linarith
      obtain ⟨w,hw,hPw⟩:=C.chart.af.surj z ⟨hzU,hzK⟩
      have hwi:w.im=s*C.h:=by
        rw [←hPw,M.strip _ hw] at hz
        exact (div_eq_iff hh.ne').1 hz
      let n:ℤ:= -⌊w.re⌋
      have hrep:w.re+(n:ℝ)∈Ico 0 1:=by
        dsimp [n]
        have hL:=Int.floor_le w.re
        have hU:=Int.lt_floor_add_one w.re
        push_cast
        constructor <;> linarith
      have hper:C.P (w+(n:ℂ))=C.P w:=C.chart.af.per hw n
      have hEq:γ (w.re+(n:ℝ))=w+(n:ℂ):=by
        apply Complex.ext <;> simp [γ,hwi]
      refine ⟨w.re+(n:ℝ),⟨hrep.1,hrep.2.le⟩,?_⟩
      change C.P (γ (w.re+(n:ℝ)))=z
      rw [hEq,hper,hPw]
  refine ⟨hcurved.continuous,hcurved,hNe,hPer,hInj,hLevel,?_⟩
  rw [←hLevel]
  have hClose:curve 0=curve 1:=by simpa using (hPer 0).symm
  exact TauCeti.isJordanCurve_image_Icc one_pos hcurved.continuous.continuousOn hClose hInj

theorem actual_level_inside_jordan {U K:Set ℂ} (hU:IsOpen U) (hUb:IsBounded U)
    (C:RingCoordinates U K) (M:MarkedRingHeight C) {s:ℝ} (hs:0<s) (hs1:s<1):
    let W:=levelInside M s
    TauCeti.IsJordanDomain W∧closure W={z|M.u z≤s}∧
      frontier W={z|M.u z=s}∧K⊆W∧closure W⊆U:=by
  let W:=levelInside M s
  have hW:IsOpen W:=isOpen_lt M.cont continuous_const
  have hClSub:closure W⊆{z|M.u z≤s}:=closure_minimal
    (fun z hz=>(show M.u z<s from hz).le) (isClosed_le M.cont continuous_const)
  have hClU:closure W⊆U:=by
    intro z hz
    by_contra hn
    have hh:=hClSub hz
    change M.u z≤s at hh
    rw [M.high z hn] at hh
    linarith
  have hCl:closure W={z|M.u z≤s}:=by
    apply subset_antisymm hClSub
    intro z hz
    change M.u z≤s at hz
    by_cases hlt:M.u z<s
    · exact subset_closure hlt
    have he:M.u z=s:=le_antisymm hz (le_of_not_gt hlt)
    have hzU:z∈U:=by
      by_contra hn
      rw [M.high z hn] at he
      linarith
    have hzK:z∉K:=by
      intro hn
      rw [M.low z hn] at he
      linarith
    obtain ⟨w,hw,hPw⟩:=C.chart.af.surj z ⟨hzU,hzK⟩
    have hwim:w.im/C.h=s:=by rwa [←hPw,M.strip _ hw] at he
    let g:ℝ→ℂ:=fun t=>C.P (w-(t:ℂ)*Complex.I)
    have hL:Tendsto g (𝓝[>] 0) (𝓝 z):=by
      have hp:ContinuousAt C.P w:=C.chart.af.diff.continuousOn.continuousAt ((isOpen_S _).mem_nhds hw)
      have hc:Continuous (fun t:ℝ=>w-(t:ℂ)*Complex.I):=by fun_prop
      have h00:w-((0:ℝ):ℂ)*Complex.I=w:=by simp
      have H:Tendsto (fun t:ℝ=>w-(t:ℂ)*Complex.I) (𝓝 (0:ℝ)) (𝓝 (w-((0:ℝ):ℂ)*Complex.I)):=hc.continuousAt.tendsto
      rw [h00] at H
      have hlim: Tendsto (fun t:ℝ=>w-(t:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 w):=
        H.mono_left nhdsWithin_le_nhds
      simpa only [g,Function.comp_def,hPw] using hp.tendsto.comp hlim
    have hMem:∀ᶠ t:ℝ in 𝓝[>] 0,g t∈W:=by
      have hSmall:∀ᶠ t:ℝ in 𝓝[>] 0,t<w.im:=(show ∀ᶠ t:ℝ in 𝓝 (0:ℝ),t<w.im from Iio_mem_nhds hw.1).filter_mono nhdsWithin_le_nhds
      filter_upwards [hSmall,self_mem_nhdsWithin] with t ht h0
      have ht0:0<t:=h0
      have hw':w-(t:ℂ)*Complex.I∈S C.h:=by
        change 0<(w-(t:ℂ)*Complex.I).im∧(w-(t:ℂ)*Complex.I).im<C.h
        simp [sub_im,mul_im];constructor <;> linarith [hw.2]
      change M.u (C.P (w-(t:ℂ)*Complex.I))<s
      rw [M.strip _ hw']
      have h1:(w-(t:ℂ)*Complex.I).im<w.im:=by simp [sub_im,mul_im];linarith
      rw [←hwim]
      exact (div_lt_div_iff_of_pos_right C.chart.af.h_pos).2 h1
    exact mem_closure_of_tendsto hL hMem
  have hFr:frontier W={z|M.u z=s}:=by
    rw [hW.frontier_eq,hCl]
    ext z
    change (M.u z≤s∧¬M.u z<s)↔M.u z=s
    constructor
    · exact fun h=>le_antisymm h.1 (le_of_not_gt h.2)
    · rintro rfl;exact ⟨le_rfl,lt_irrefl _⟩
  have hJ:TauCeti.IsJordanCurve (frontier W):=hFr.symm ▸ (actual_level_curve_geometry C M hs hs1).2.2.2.2.2.2
  have hB:IsBounded W:=hUb.subset (subset_closure.trans hClU)
  have hCon:IsConnected W:=by
    rw [hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hW hB]
    exact hJ.isConnected_filledHull_sdiff
  exact ⟨⟨hW,hCon,hB,hJ⟩,hCl,hFr,fun z hz=>by change M.u z<s;rw [M.low z hz];exact hs,hClU⟩

end GeneralMultibrot.ActualAnalyticRingLevel
