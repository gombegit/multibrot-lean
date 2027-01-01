/- Actual B8→B10 marked disk comparison. A full parent projected
disk lifts to the true selected child's filled annular end, then
to its normalized punctured disk. Calibration uses the actual
common strip point on both sides, not an arbitrary chosen branch.
The entire normalized image is in the child's OWN ring outside
its cap; the lower-ring refinement uses the marked strip later. -/
module
public import GeneralMultibrot.ActualPhaseAB10LocalBundle
public import GeneralMultibrot.ActualNormalizedParentProjectionGlobalGap
public import GeneralMultibrot.ActualNestedOuterLink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 4500000
local notation "𝔻"=>ball (0:ℂ) 1

/-- The whole honest normalized punctured disk maps with nowhere
vanishing derivative to its physical plane projection. -/
theorem actual_normalized_projection_local_inj {Y K:Set ℂ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    {Ω:Set ℂ}{p:ℂ→ℂ}(hp:Univ Ω p)(hΩ:Ω⊆𝔻):
    ∀z∈𝔻,∃V:Set ℂ,IsOpen V∧z∈V∧InjOn (A.Q∘D.φ∘p) V:=by
  let Φ:=A.Q∘D.φ∘p
  have hDd:MapsTo D.φ 𝔻 A.D:=D.φb.mapsTo
  have hPm:MapsTo p 𝔻 𝔻:=hp.maps.mono_right hΩ
  have hΦd:DifferentiableOn ℂ Φ 𝔻:=(A.Qdiff.comp D.φd hDd).comp hp.diff hPm
  intro z hz
  have hpz:p z∈𝔻:=hPm hz
  have hφz:D.φ (p z)∈A.D:=D.φb.mapsTo hpz
  have hφne:deriv D.φ (p z)≠0:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D.φd D.φb.injOn hpz
  have hpD:HasDerivAt p (deriv p z) z:=(hp.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hDD:HasDerivAt D.φ (deriv D.φ (p z)) (p z):=(D.φd.differentiableAt (isOpen_ball.mem_nhds hpz)).hasDerivAt
  have hAD:HasDerivAt A.Q (deriv A.Q (D.φ (p z))) (D.φ (p z)):=(A.Qdiff.differentiableAt (A.Dopen.mem_nhds hφz)).hasDerivAt
  have hComp:HasDerivAt Φ (deriv A.Q (D.φ (p z))*(deriv D.φ (p z)*deriv p z)) z:=hAD.comp z (hDD.comp z hpD)
  have hNe:deriv Φ z≠0:=by rw[hComp.deriv];exact mul_ne_zero (A.Qregular _ hφz) (mul_ne_zero hφne (hp.deriv_ne _ hz))
  have hs:HasStrictDerivAt Φ (deriv Φ z) z:=(hΦd.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  obtain ⟨V,hV,hVo,hzV⟩:=_root_.eventually_nhds_iff.1 (hs.hasStrictFDerivAt_equiv hNe).eventually_left_inverse
  exact ⟨V,hVo,hzV,fun x hx y hy he=>by change Φ x=Φ y at he;rw[←hV x hx,←hV y hy,he]⟩

/-- The exact parent-to-child disk transfer, pinned at one common
actual point. The child's entire image stays in its own normalized
ring outside the true cap. -/
theorem actual_marked_cross_disk_lift {Y K:Set ℂ}{r:ℕ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (T:Fin r→Set ℂ)(hT:∀j,T j⊆K)
    {p:ℂ→ℂ}(hp:Univ (𝔻\⋃j,D.ψ '' (A.H '' T j)) p)
    (Q:RingCoordinates 𝔻 (D.ψ '' A.C))(hQ:Q.h=A.h)
    (hPhys:∀z∈S Q.h,A.Q (D.φ (Q.P z))=A.P z)
    {Φ:ℂ→ℂ}(hΦd:DifferentiableOn ℂ Φ 𝔻)(hΦm:MapsTo Φ 𝔻 Y)
    {u v:ℂ}(hu:u∈𝔻)(hv:v∈𝔻)(hRing:p v∈𝔻\D.ψ '' A.C)
    (hEq:Φ u=A.Q (D.φ (p v))):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧G u=v∧
      (∀z∈𝔻,A.Q (D.φ (p (G z)))=Φ z)∧
      MapsTo (p∘G) 𝔻 (𝔻\D.ψ '' A.C):=by
  obtain ⟨s,hs,hsP⟩:=Q.chart.af.surj _ hRing
  have hsA:s∈S A.h:=by rwa[←hQ]
  have hsEq:A.P s=Φ u:=by
    rw[←hPhys s hs,hsP,←hEq]
  obtain ⟨τ,hτd,hτm,hτP,hτu⟩:=A.U.af.lift 𝔻 isOpen_ball (convex_ball _ _) Φ hΦd hΦm u hu s hsA hsEq
  have hτQ:MapsTo τ 𝔻 (S Q.h):=by rwa[hQ]
  let L:=Q.P∘τ
  have hLm:MapsTo L 𝔻 (𝔻\D.ψ '' A.C):=Q.chart.af.maps.comp hτQ
  have hLd:DifferentiableOn ℂ L 𝔻:=Q.chart.af.diff.comp hτd hτQ
  have hHole:∀j:Fin r,D.ψ '' (A.H '' T j)⊆D.ψ '' A.C:=by
    intro j
    rw[←A.HC]
    exact image_mono (image_mono (hT j))
  have hLsub:MapsTo L 𝔻 (𝔻\⋃j,D.ψ '' (A.H '' T j)):=by
    intro z hz
    refine ⟨(hLm hz).1,?_⟩
    intro H
    obtain ⟨j,hj⟩:=mem_iUnion.1 H
    exact (hLm hz).2 (hHole j hj)
  have hLu:L u=p v:=by dsimp[L];rw[hτu,hsP]
  obtain ⟨G,hGd,hGm,hGproj,hGu⟩:=hp.lift L hLd hLsub u hu v hv hLu.symm
  refine ⟨G,hGd,hGm,hGu,?_,?_⟩
  · intro z hz
    rw[hGproj z hz]
    change A.Q (D.φ (Q.P (τ z)))=Φ z
    rw[hPhys _ (hτQ hz),hτP _ hz]
  · intro z hz
    change p (G z)∈𝔻\D.ψ '' A.C
    rw[hGproj _ hz]
    exact hLm hz

/-- The common B8 middle pin fixes the entire comparison on the
same marked strip. In particular the map of the origin is within
the SUM of the two real measured middle bounds. -/
theorem actual_common_marked_cross_disk {Y K:Set ℂ}{r:ℕ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (T:Fin r→Set ℂ)(hT:∀j,T j⊆K)
    {p:ℂ→ℂ}(hp:Univ (𝔻\⋃j,D.ψ '' (A.H '' T j)) p)
    (Q:RingCoordinates 𝔻 (D.ψ '' A.C))(hQ:Q.h=A.h)
    (hPhys:∀z∈S Q.h,A.Q (D.φ (Q.P z))=A.P z)
    {Φ l l':ℂ→ℂ}{h C C':ℝ}
    (hΦd:DifferentiableOn ℂ Φ 𝔻)(hΦm:MapsTo Φ 𝔻 Y)
    (hl:DifferentiableOn ℂ l (S h))(hlm:MapsTo l (S h) 𝔻)
    (hl':DifferentiableOn ℂ l' (S h))(hlm':MapsTo l' (S h) 𝔻)
    (hCommon:∀z∈S h,Φ (l z)=A.Q (D.φ (p (l' z))))
    {w:ℂ}(hw:w∈S h)(hRing:p (l' w)∈𝔻\D.ψ '' A.C)
    (hC:dd 0 (l w)≤C)(hC':dd 0 (l' w)≤C'):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧dd 0 (G 0)≤C+C'∧
      (∀z∈𝔻,A.Q (D.φ (p (G z)))=Φ z)∧
      EqOn (G∘l) l' (S h)∧MapsTo (p∘G) 𝔻 (𝔻\D.ψ '' A.C):=by
  obtain ⟨G,hGd,hGm,hPin,hProj,hOwnRing⟩:=actual_marked_cross_disk_lift A D T hT hp Q hQ hPhys
    hΦd hΦm (hlm hw) (hlm' hw) hRing (hCommon w hw)
  have hEq:EqOn (G∘l) l' (S h):=lift_eq (q:=A.Q∘D.φ∘p) (convex_S h).isPreconnected
    (hGd.continuousOn.comp hl.continuousOn hlm) hl'.continuousOn
    (fun z hz=>actual_normalized_projection_local_inj A D hp sdiff_subset (G (l z)) (hGm (hlm hz)))
    (fun z hz=>(hProj (l z) (hlm hz)).trans (hCommon z hz)) hw hPin
  have h0:‖(0:ℂ)‖<1:=by simp
  have hG0:‖G 0‖<1:=mem_ball_zero_iff.1 (hGm (mem_ball_self one_pos))
  have hGw:‖G (l w)‖<1:=mem_ball_zero_iff.1 (hGm (hlm hw))
  have hBound:dd 0 (G 0)≤C+C':=by
    have H:=dd_tri h0 hGw hG0
    rw[dd_comm (G (l w)) (G 0)] at H
    have H':dd (G 0) (G (l w))≤dd 0 (l w):=dd_map hGd hGm h0 (mem_ball_zero_iff.1 (hlm hw))
    rw[hPin] at H H'
    linarith
  exact ⟨G,hGd,hGm,hBound,hProj,hEq,hOwnRing⟩

/-- Actual consecutive physical parent/child data: the whole parent
disk maps into the true new global flower complement by the
already proved physical gap lemma, not merely along the strip.
The common marked strip pins the resulting whole-disk transfer. -/
theorem actual_common_marked_cross_disk_from_parent {p q r:ℕ}{V:Set ℂ}
    (Bset:Fin p→Set ℂ)(T:Fin (p*q)→Set ℂ)
    (hT:∀i:Fin p,∀j:Fin q,T (childPhase i j)⊆Bset i)
    (hDis:Pairwise (Disjoint on Bset))(i:Fin p)
    (B:FilledEnd (V\⋃k,Bset k) (Bset i))
    {b:ℂ}(D:DiskCoordinates B.D b)(hBV:∀k,Bset k⊆V)
    {p₀:ℂ→ℂ}(hp₀:Univ (𝔻\⋃j,D.ψ '' (B.H '' T (childPhase i j))) p₀)
    (j:Fin q)(A:FilledEnd (V\⋃k,T k) (T (childPhase i j)))
    {a:ℂ}(E:DiskCoordinates A.D a)
    (J:Fin r→Set ℂ)(hJ:∀u,J u⊆T (childPhase i j))
    {p₁:ℂ→ℂ}(hp₁:Univ (𝔻\⋃u,E.ψ '' (A.H '' J u)) p₁)
    (Q:RingCoordinates 𝔻 (E.ψ '' A.C))(hQ:Q.h=A.h)
    (hPhys:∀z∈S Q.h,A.Q (E.φ (Q.P z))=A.P z)
    {l l':ℂ→ℂ}{h C C':ℝ}
    (hl:DifferentiableOn ℂ l (S h))(hlm:MapsTo l (S h) 𝔻)
    (hl':DifferentiableOn ℂ l' (S h))(hlm':MapsTo l' (S h) 𝔻)
    (hCommon:∀z∈S h,B.Q (D.φ (p₀ (l z)))=A.Q (E.φ (p₁ (l' z))))
    {w:ℂ}(hw:w∈S h)(hRing:p₁ (l' w)∈𝔻\E.ψ '' A.C)
    (hC:dd 0 (l w)≤C)(hC':dd 0 (l' w)≤C'):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧dd 0 (G 0)≤C+C'∧
      (∀z∈𝔻,A.Q (E.φ (p₁ (G z)))=B.Q (D.φ (p₀ z)))∧
      EqOn (G∘l) l' (S h)∧MapsTo (p₁∘G) 𝔻 (𝔻\E.ψ '' A.C):=by
  let Φ:=B.Q∘D.φ∘p₀
  have hΦd:DifferentiableOn ℂ Φ 𝔻:=
    ((B.Qdiff.comp D.φd D.φb.mapsTo).comp hp₀.diff (hp₀.maps.mono_right sdiff_subset))
  have hΦm:MapsTo Φ 𝔻 (V\⋃k,T k):=
    (actual_normalized_parent_projection_global_gap Bset T hT hDis i B D hBV).comp hp₀.maps
  exact actual_common_marked_cross_disk A E J hJ hp₁ Q hQ hPhys hΦd hΦm hl hlm hl' hlm'
    hCommon hw hRing hC hC'

end GeneralMultibrot.ActualPhaseAB10
