/- Glue both actual half-lifts through the exact selected star
section. The resulting continuous proper strip path belongs to
the very selected canonical Arc and meets its prescribed interior
lift at middle time. No independent near/far deck normalization. -/
module
public import GeneralMultibrot.ActualDLH4PinnedStarHalfLift
public import GeneralMultibrot.CanonicalActualGapMarkedClass
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
local notation "J" => Ioo (0:ℝ) 1

theorem actual_H4_glue_pinned_half_paths {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(HS:Sys Y N P h)(a:Arc P h)
    {w:ℂ}(hw:w∈S (h a.e))
    (α:ProperIdealPath (h a.e) 0 w.im univ univ)
    (γ:ProperIdealPath (h a.f) 0 (a.T w).im univ univ)
    (hα:α.path 1=w)(hγ:γ.path 1=a.T w):
    ∃ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      ζ.path ⟨1/2,by norm_num,by norm_num⟩=w∧
      ζ.path 0=α.path 0∧
      (∀t∈Ioo (0:I) 1,ζ.path ⟨(t:ℝ)/2,by linarith [t.2.1],by linarith [t.2.2]⟩=α.path t)∧
      (∀t∈Ioo (0:I) 1,a.T (ζ.path ⟨1-(t:ℝ)/2,by linarith [t.2.2],by linarith [t.2.1]⟩)=γ.path t):=by
  obtain ⟨r,_,_,hrJ,hr,_⟩:=actual_far_boundary_both HS a
  let f:=a.T'∘(actualProperPath γ).extend
  have hm:MapsTo (actualProperPath γ).extend J (S (h a.f)):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact γ.interior _ ht
  have fc:ContinuousOn f J:=a.L.d'.continuousOn.comp (actualProperPath γ).continuous_extend.continuousOn hm
  have fm:MapsTo f J (S (h a.e)):=a.L.m'.comp hm
  have hf0:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 ((r (γ.path 0).re:ℂ)+h a.e*Complex.I)):=
    ((hr _).mono_right nhdsWithin_le_nhds).comp (actual_proper_lower_start_limit γ)
  have hγ1:Tendsto (actualProperPath γ).extend (𝓝[<] (1:ℝ)) (𝓝 (a.T w)):=by
    simpa [Path.extend_one,hγ] using (actualProperPath γ).continuous_extend.continuousAt.tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have hf1:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 w):=by
    rw [←a.L.l w hw]
    exact ((a.L.d'.continuousOn.continuousAt
      ((GeneralMultibrot.CanonicalQuadCore.isOpen_S _).mem_nhds (a.L.m hw))).tendsto.comp hγ1)
  obtain ⟨seg,hseg0,hseg1,hseg⟩:=actual_complete_strip_path (e:=h a.e) (f:=w.im) fc fm hf0 hf1 (by simp) rfl
  let u:=(actualProperPath α)
  let v:Path w (seg.path 0):=((actualProperPath seg).symm).cast hseg1.symm rfl
  let u':Path (α.path 0) w:=u.cast rfl hα.symm
  let L:=u'.trans v
  have hInterior:∀t∈Ioo (0:I) 1,L t∈S (h a.e):=by
    intro t ht
    dsimp [L];rw [Path.trans_apply];split_ifs with ht2
    · let j:I:=⟨2*(t:ℝ),by linarith [t.2.1],by linarith⟩
      have hj0:0<j:=by change 0<2*(t:ℝ);linarith [show 0<(t:ℝ) from ht.1]
      by_cases hj:j=1
      · change α.path j∈S (h a.e);rw [hj,hα];exact hw
      · exact α.interior j ⟨hj0,lt_of_le_of_ne j.2.2 hj⟩
    · let j:I:=⟨2*(t:ℝ)-1,by linarith,by linarith [t.2.2]⟩
      let z:=unitInterval.symm j
      have hz: z∈Ioo (0:I) 1:=by
        change 0<1-(j:ℝ)∧1-(j:ℝ)<1
        dsimp [j];constructor <;> linarith [show (t:ℝ)<1 from ht.2]
      exact seg.interior z hz
  let ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=
    ⟨L.toContinuousMap,hInterior,⟨trivial,by change (L 0).im = 0; rw [show L 0=α.path 0 from L.source];exact α.start.2⟩,
      ⟨by change (L 1).re ∈ a.J; rw [show L 1=seg.path 0 from L.target,hseg0];simpa using hrJ (mem_univ (γ.path 0).re),
        by change (L 1).im = h a.e; rw [show L 1=seg.path 0 from L.target,hseg0];simp⟩⟩
  refine ⟨ζ,?_,L.source,?_,?_⟩
  · change L ⟨1/2,by norm_num,by norm_num⟩=w
    dsimp [L]
    rw [Path.trans_apply,dif_pos (by norm_num)]
    let m:I := ⟨2*(1/2:ℝ),by norm_num,by norm_num⟩
    change α.path m = w
    rw [show m=1 by apply Subtype.ext; norm_num [m],hα]
  · intro t ht
    change L _=_
    dsimp [L]
    rw [Path.trans_apply,dif_pos (by change (t:ℝ)/2≤1/2;linarith [t.2.2])]
    change α.path _=α.path t
    congr 1
    apply Subtype.ext
    ring
  · intro t ht
    let v':I:=⟨1-(t:ℝ)/2,by linarith [t.2.2],by linarith [t.2.1]⟩
    have hV:1/2<(v':ℝ):=by dsimp [v'];linarith [show (t:ℝ)<1 from ht.2]
    change a.T (L v')=γ.path t
    dsimp [L];rw [Path.trans_apply,dif_neg (not_le.mpr hV)]
    let m:I:=⟨2*(v':ℝ)-1,by linarith,by linarith [v'.2.2]⟩
    have he:unitInterval.symm m=t:=by apply Subtype.ext;change 1-(2*(v':ℝ)-1)=(t:ℝ);dsimp [v'];ring
    change a.T (seg.path (unitInterval.symm m)) =γ.path t
    rw [he,hseg t ht]
    change a.T (a.T' ((actualProperPath γ).extend (t:ℝ))) = γ.path t
    rw [Path.extend_apply _ t.2]
    exact a.L.r _ (γ.interior t ht)
end GeneralMultibrot.ActualDLRealAttachment
