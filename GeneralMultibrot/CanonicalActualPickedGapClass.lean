/-
Private general-degree Multibrot. The simultaneous accessible
wide representative in the common actual universal upper half
plane comes with the EXACT two originally chosen real side marks
and the exact terminal flower transition.  Complete the actual
physical geodesic and its actual two ordinary lifts together,
with the same parametrization. This is the representative put
into the actual inverse fine gap, rather than an arbitrarily
renormalized representative or only equal physical images.
-/
module
public import GeneralMultibrot.CanonicalActualGapSideLabels
public import GeneralMultibrot.CanonicalCompletedMarkedArc
public import GeneralMultibrot.CanonicalOrdinaryDeckFree

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2300000

/-- The actual physical completed representative of the chosen
marked HP geodesic, with both complete ordinary endpoint records
and its precise source-strip proper class. The physical and lifted
paths have identical positive-time parametrization. -/
theorem actual_picked_geodesic_full_gap_class {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
    (H : Sys Y N P h) {base : ι} {a b : ℝ} (hab : a≠b)
    (m : HPOrdinaryPoint H base a) (n : HPOrdinaryPoint H base b)
    {p q : ℂ}
    (hp : Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic a b] (a:ℂ)) (𝓝 p))
    (hq : Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic a b] (b:ℂ)) (𝓝 q)) :
    ∃ η : Path p q,η '' Ioo (0:I) 1=physicalHP (P base) (h base) ''hpGeodesic a b∧
      (∀ t∈Ioo (0:I) 1,η t∈Y)∧
      ∃ T T',∃ L : Lift (P m.e) (P n.e) (h m.e) (h n.e) T T',
        (∀ z∈S (h m.e),T z=n.T' (m.T z))∧
        ∃ e : ℝ,∃ β : ProperIdealPath (h m.e) 0 e univ univ,
          β.path 0=(m.mark:ℂ)∧(∀ t∈Ioo (0:I) 1,P m.e (β.path t)=η t)∧
          ((m.e=n.e∧e=0∧∃ k : ℤ,β.path 1=((n.mark-(k:ℝ)):ℂ)∧
              (∀ z∈S (h m.e),T z=z+k))∨
            (e=h m.e∧Nt (h m.e) (h n.e) T∧(β.path 1).re∈Jv (h m.e) (h n.e) T∧
              Tendsto T (𝓝[S (h m.e)] (β.path 1)) (𝓝[S (h n.e)] (n.mark:ℂ)))) := by
  obtain ⟨γ,hγ,hIm⟩ := actual_hp_path_any hab
  have hm (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : γ.extend t∈hpGeodesic a b := by
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hγ _ ht
  have gL : Tendsto γ.extend (𝓝[>] (0:ℝ)) (𝓝[hpGeodesic a b] (a:ℂ)) :=
    by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (γ.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
          (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        exact hm _ ht
  have gR : Tendsto γ.extend (𝓝[<] (1:ℝ)) (𝓝[hpGeodesic a b] (b:ℂ)) :=
    by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (γ.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
          (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
        exact hm _ ht
  have gL' : Tendsto γ.extend (𝓝[>] (0:ℝ)) (𝓝[upperHP] (a:ℂ)) :=
    gL.mono_right (nhdsWithin_mono _ (fun z hz=>hz.1))
  have gR' : Tendsto γ.extend (𝓝[<] (1:ℝ)) (𝓝[upperHP] (b:ℂ)) :=
    gR.mono_right (nhdsWithin_mono _ (fun z hz=>hz.1))
  let ζ := m.T'∘sl (h base)∘γ.extend
  let ξ := n.T'∘sl (h base)∘γ.extend
  have sm : MapsTo (sl (h base)∘γ.extend) (Ioo 0 1) (S (h base)) :=
    fun t ht=>sl_maps (H.pos base) (hm t ht).1
  have sc : ContinuousOn (sl (h base)∘γ.extend) (Ioo 0 1) :=
    (sl_diff _).continuousOn.comp γ.continuous_extend.continuousOn (fun t ht=>(hm t ht).1)
  have ζc : ContinuousOn ζ (Ioo 0 1) := m.L.d'.continuousOn.comp sc sm
  have ζm : MapsTo ζ (Ioo 0 1) (S (h m.e)) := m.L.m'.comp sm
  have ξm : MapsTo ξ (Ioo 0 1) (S (h n.e)) := n.L.m'.comp sm
  have ζL : Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S (h m.e)] (m.mark:ℂ)) := m.inverse_limit.comp gL'
  have ξR : Tendsto ξ (𝓝[<] (1:ℝ)) (𝓝[S (h n.e)] (n.mark:ℂ)) := n.inverse_limit.comp gR'
  let F := physicalHP (P base) (h base)
  let η := Path.ofContinuousOnIoo one_pos
    ((physicalHP_cont H base).comp γ.continuous_extend.continuousOn (fun t ht=>(hm t ht).1))
    (hp.comp gL) (hq.comp gR)
  have hηP (t : I) (ht : t∈Ioo (0:I) 1) : η t=F (γ t) := by
    have he := Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos)
      ((physicalHP_cont H base).comp γ.continuous_extend.continuousOn (fun t ht=>(hm t ht).1))
      (hp.comp gL) (hq.comp gR) ht
    simpa [η,F,AffineMap.lineMap_apply_ring,Path.extend_apply] using he
  have hηIm : η '' Ioo (0:I) 1=F ''hpGeodesic a b := by
    rw [show η '' Ioo (0:I) 1=(F∘γ) '' Ioo (0:I) 1 from (show EqOn η (F∘γ) (Ioo (0:I) 1) from hηP).image_eq,
      image_comp,hIm]
  have hηM (t : I) (ht : t∈Ioo (0:I) 1) : η t∈Y := by rw [hηP t ht];exact physicalHP_maps H base (hγ t ht).1
  have hζP (t : I) (ht : t∈Ioo (0:I) 1) : P m.e (ζ (t:ℝ))=η t := by
    rw [hηP t ht]
    change P m.e (m.T' (sl (h base) (γ.extend (t:ℝ))))=P base (sl (h base) (γ t))
    rw [Path.extend_apply _ t.2,m.L.symm.c _ (sl_maps (H.pos _) (hγ t ht).1)]
  let T := n.T'∘m.T
  let T' := m.T'∘n.T
  let L : Lift (P m.e) (P n.e) (h m.e) (h n.e) T T' := m.L.trans n.L.symm
  have hT (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : T (ζ t)=ξ t := by
    change n.T' (m.T (m.T' (sl (h base) (γ.extend t))))=n.T' (sl (h base) (γ.extend t))
    have hS : sl (h base) (γ.extend t)∈S (h base) := sm ht
    rw [m.L.r _ hS]
  have hInv (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : T' (ξ t)=ζ t := by
    rw [←hT t ht,L.l _ (ζm ht)]
  refine ⟨η,hηIm,hηM,T,T',L,fun _ _=>rfl,?_⟩
  rcases H.dich L with hN|⟨hij,k,hTk⟩
  · let bArc : Arc P h := ⟨m.e,n.e,T,T',L,hN⟩
    obtain ⟨r,_,_,hrm,hrl,hrT⟩ := actual_far_boundary_both H bArc
    have ζR : Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((r n.mark:ℂ)+h m.e*Complex.I)) := by
      refine (((hrl n.mark).mono_right nhdsWithin_le_nhds).comp ξR).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact hInv t ht
    obtain ⟨β,h0,h1,hβ⟩ := actual_complete_strip_path (e:=0) (f:=h m.e) ζc ζm
      (ζL.mono_right nhdsWithin_le_nhds) ζR (by simp) (by simp)
    refine ⟨h m.e,β,h0,fun t ht=>(congrArg (P m.e) (hβ t ht)).trans (hζP t ht),Or.inr ⟨rfl,hN,?_,?_⟩⟩
    · rw [h1];simpa [bArc,Arc.J] using hrm (mem_univ n.mark)
    · rw [h1];exact hrT n.mark
  · have ζR : Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((n.mark-(k:ℝ)):ℂ)) := by
      have he := (ξR.mono_right nhdsWithin_le_nhds).sub_const (k:ℂ)
      refine he.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [←hT t ht,hTk _ (ζm ht)]
      ring
    obtain ⟨β,h0,h1,hβ⟩ := actual_complete_strip_path (e:=0) (f:=0) ζc ζm
      (ζL.mono_right nhdsWithin_le_nhds) ζR (by simp) (by simp)
    exact ⟨0,β,h0,fun t ht=>(congrArg (P m.e) (hβ t ht)).trans (hζP t ht),
      Or.inl ⟨hij,rfl,k,h1,hTk⟩⟩

end GeneralMultibrot.CanonicalIdeal
