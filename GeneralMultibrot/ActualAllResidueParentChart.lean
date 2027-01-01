/-
Private general-degree Multibrot. Genuine shifted parent chart in every
phase i+1, including the critical residue i=p−1 where the old tail is
zero and the actual filled set is the original old critical fill.
-/
module
public import GeneralMultibrot.ActualRelativeSectorChart
public import GeneralMultibrot.ActualHybridPositivePhaseChart

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualHybridPositivePhaseChart
noncomputable section
namespace GeneralMultibrot.ActualAllResidueParentChart
set_option maxHeartbeats 1600000

theorem actual_parent_chart_every_residue {d p i:ℕ} (hd:2≤d) (hp:0<p) (hi:i<p)
    {c a:ℂ} (L:LittleReturn d c p)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[p]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀k:ℕ,0<k→k<p→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a) :
    let F:=(criticalIter d c)^[p]
    let G:=(criticalIter d c)^[p-i-1]
    let K:=(criticalIter d c)^[i+1] '' littleFill L
    let J':=J∘G
    ∃ V V':Set ℂ,G '' K=littleFill L ∧ IsCompact K ∧ K⊆filledJuliaSet d c∧
      IsOpen V ∧ IsOpen V' ∧ K⊆V' ∧ V'⊆V ∧
      ContinuousOn J' V∧InjOn J' V∧(∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (J' '' W))∧
      J' '' K=filledJuliaSet d a∧(∀z∈V',J' (F z)=criticalIter d a (J' z))∧
      (∀z∈K,∀ᶠ w in 𝓝 z,F w∈K→w∈K) := by
  dsimp only
  by_cases h:i+1<p
  · have he:p-i-1=p-(i+1):=by omega
    obtain ⟨hG,hW,_,_,hK,hKG,hVo',hVo'',hKV',hV'V,hJ'c,hJ'i,hJ'o,hJ'img,hJ'Conj,hBack⟩:=
      actual_positive_phase_chart (i:=i+1) hd hp (by omega) h L hU hVc hVb hVf hSkip h0
        hJc hJi hOpen hVo hKV hVU hConj hImg
    rw [he]
    exact ⟨_,_,hG,hK,hKG,hVo',hVo'',hKV',hV'V,hJ'c,hJ'i,hJ'o,hJ'img,hJ'Conj,hBack⟩
  · have hi':i+1=p:=by omega
    have he:p-i-1=0:=by omega
    rw [hi',he,iterate_zero,Function.comp_id,image_id,actual_return_image_little_fill hd L hU hVc hVb h0]
    have hKG:littleFill L⊆filledJuliaSet d c:=by
      intro z hz
      exact littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,z,hz,rfl⟩)
    have hV0V:V0⊆L.V:=hVU.trans (subset_closure.trans L.closureIn)
    refine ⟨L.V,V0,rfl,littleFill_isCompact L,hKG,L.Vopen,hVo,hKV,hV0V,hJc,hJi,hOpen,hImg,hConj,?_⟩
    intro z hz
    filter_upwards [hVo.mem_nhds (hKV hz)] with w hw hF
    intro k
    cases k with
    | zero=>simpa using hVU hw
    | succ k=>rw [iterate_succ_apply];exact hF k

end GeneralMultibrot.ActualAllResidueParentChart
