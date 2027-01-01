/- AL6.5 genuine complete local vertical representative from a
given proper global access lying in an actual old ring. The
lower coordinate is pinned by the true same-hole global lift;
the upper physical Green cap landing determines one finite
upper local real mark. Thus the same-gate proper homotopy needs
no separately supplied local lift or ideal endpoint. -/
module
public import GeneralMultibrot.ActualALLocalAccessFromGlobal
public import GeneralMultibrot.ActualALUpperAccessLift
public import GeneralMultibrot.ActualALCutCellSameGate
public import GeneralMultibrot.ActualPhaseACutCellLowerTail

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualAnnularGateCuts
open GeneralMultibrot.ActualALCutCellSameGate GeneralMultibrot.ActualALUpperAccessLift
open GeneralMultibrot.ActualALLocalAccessFromGlobal GeneralMultibrot.ActualPhaseACutCellLowerTail
noncomputable section
namespace GeneralMultibrot.ActualALCutCellLocalAccess
set_option maxHeartbeats 2400000

theorem actual_cutcell_global_to_local_proper {d:ℕ}{hd:2≤d}{c:ℂ}{X Ω K Y:Set ℂ}{H:ℝ}
    (B:CutCell hd c X Ω K H)(hΩ:IsOpen Ω)(hK:IsCompact K)(hKΩ:K⊆Ω)
    {Q θ:ℂ→ℂ}{h:ℝ}(A:UniversalEnd Y (𝓝ˢ K) θ Q h)(hInc:Ω\K⊆Y)
    {f:ℝ}{J L:Set ℝ}(α:ProperIdealPath h 0 f J L)
    (hInside:∀t∈Ioo (0:I) 1,Q (α.path t)∈Ω\K)
    {z:ℂ}(hz:z∈frontier Ω)
    (hFar:Tendsto (Q∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝 z)):
    ∃β:ProperIdealPath B.h 0 B.h univ univ,
      B.Q (-(β.path 1).re)=z∧∀t∈Ioo (0:I) 1,B.R (-Complex.I*β.path t)=Q (α.path t):=by
  let P:ℂ→ℂ:=fun z=>B.R (-Complex.I*z)
  let C:=actual_annular_as_lower_AF (hΩ.sdiff hK.isClosed) B.ann B.onto B.fibers B.low
  have hFib(u:ℂ)(hu:u∈S B.h)(v:ℂ)(hv:v∈S B.h)(he:P u=P v):∃n:ℤ,v=u+n:=by
    obtain ⟨n,hn⟩:=B.fibers _ (rotate_to_vertical hu) _ (rotate_to_vertical hv) he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination Complex.I*hn+(v-u+(n:ℂ))*Complex.I_sq
  obtain ⟨E,r,τ,hr,hrh,hτ,hτh,hTi,hCov⟩:=actual_cutcell_global_lower_band B hΩ hK.isClosed A hInc
  obtain ⟨ζ,ζc,ζm,ζP,x,hNear⟩:=actual_local_global_lower_access (hΩ.sdiff hK.isClosed) C A.af hFib
    E hr hrh hτ hτh hTi hCov α hInside
  let Q':ℝ→ℂ:=fun x=>B.Q (-x)
  have Qc:Continuous Q':=B.Qcontinuous.comp continuous_neg
  have Qfib(s t:ℝ):Q' s=Q' t↔∃n:ℤ,t=s+n:=by
    dsimp[Q']
    rw [B.Qfibers]
    constructor
    · rintro ⟨n,hn⟩;exact ⟨-n,by push_cast;linarith⟩
    · rintro ⟨n,hn⟩;exact ⟨-n,by push_cast;linarith⟩
  obtain ⟨y,hy⟩:=B.Qsurj z hz
  have hQz:Q' (-y)=z:=by simpa[Q'] using hy
  have hγc:ContinuousOn (Q∘(actualProperPath α).extend) (Ioo 0 1):=A.af.diff.continuousOn.comp
    (actualProperPath α).continuous_extend.continuousOn (fun t ht=>by
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact α.interior _ ht)
  obtain ⟨v,hv,hζFar⟩:=actual_one_hole_upper_limit_from_physical hK hΩ hKΩ C hFib
    Qc (fun t=>B.Qfrontier (-t)) Qfib (actual_cutcell_horizontal_upper_limit B)
    ζc hγc ζm ζP (a:= -y) (hQz.symm ▸ hFar)
  let p:=Path.ofContinuousOnIoo (show (0:ℝ)<1 from zero_lt_one) ζc
    (hNear.mono_right nhdsWithin_le_nhds) (hζFar.mono_right nhdsWithin_le_nhds)
  have hp(t:I)(ht:t∈Ioo (0:I) 1):p t=ζ (t:ℝ):=by
    have he:=Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from zero_lt_one) ζc
      (hNear.mono_right nhdsWithin_le_nhds) (hζFar.mono_right nhdsWithin_le_nhds) ht
    simpa [p,AffineMap.lineMap_apply_ring] using he
  let β:ProperIdealPath B.h 0 B.h univ univ:=
    ⟨p.toContinuousMap,fun t ht=>by rw [show p.toContinuousMap t=p t from rfl,hp t ht];exact ζm ht,
      ⟨trivial,by simp [p.source]⟩,⟨trivial,by simp [p.target]⟩⟩
  refine ⟨β,?_,fun t ht=>?_⟩
  · change B.Q (-(p 1).re)=z
    rw [p.target]
    simpa [Q'] using hv.trans hQz
  · change P (p t)=Q (α.path t)
    rw [hp t ht]
    change B.R (-Complex.I*ζ t)=Q (α.path t)
    rw [ζP _ ht,Path.extend_apply _ t.2]
    rfl

end GeneralMultibrot.ActualALCutCellLocalAccess
