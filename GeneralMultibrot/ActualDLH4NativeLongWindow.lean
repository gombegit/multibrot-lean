/-
At the longer depth, the exact bounded native ordinary return
band (18 turns) gives the ACTUAL closed deepest sector window.
Use the retained physical source and target local ring charts
of the same NativeReturnData, their literal true d^s return
cover and true marker ray palette. The native old-ring band is
transferred without additive distortion by a degree-one real
map. The reference zero ray is pinned by its true ordinary
direction, not arbitrary equality of phases across charts.
Source recovery only; fresh kernel check pending.
-/
module
public import GeneralMultibrot.ActualDLH4NativeRelativeReturnData
public import GeneralMultibrot.ActualDLH4PhysicalWindowEndpointLow
public import GeneralMultibrot.ActualDLH4WindowEndpoint
public import GeneralMultibrot.ActualDLPhysicalExactWindowBand
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalExactWindowBand
open GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDynamicalSectorSeparation
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2800000

theorem actual_H4_native_long_window_terminal {d p s:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)(hD:36<d^s)
    {Y K E B:Set ℂ}(A:FilledEnd Y K)
    (hEc:IsCompact E)(hEG:E⊆filledJuliaSet d c)(hBc:IsCompact B)(hBG:B⊆filledJuliaSet d c)
    (D:RingCoordinates A.D (A.H ''E))(C:RingCoordinates A.D (A.H ''B))
    (G:NativeReturnData (d:=d) (t:=p*s) (e:=d^s) (c:=c) A D C)
    (Rnew:ReflectedOrdinaryEnd D.theta D.P D.h)
    (R₀:ReflectedOrdinaryEnd G.source.theta G.source.P G.source.h)
    (R₁:ReflectedOrdinaryEnd G.target.theta G.target.P G.target.h)
    (Base:RaySector hd c)(hBase:Base.x∈B)
    (P:Fin (d^s)→RaySector hd c)(W:RaySector hd c)
    (hPI:Injective (fun i=>(P i).x))(hP:∀i,(P i).x∈E∧Disjoint E (P i).reg∧closure (P i).reg∩E={(P i).x})
    (hPW:∀i,(P i).x≠W.x)(hW:W.x∈E)(hMat:(E∩W.reg).Nonempty∧(E∩W.opp.reg).Nonempty)
    (hAO:StrictMono (fun i=>(P i).A))(hA1:∀i,(P i).A<(P ⟨0,by omega⟩).A+1)
    (hRight:(P ⟨18,by omega⟩).A<W.B)(hLeft:W.A+1<(P ⟨d^s-18,by omega⟩).A)
    (hPower:∀i,(phaseAngle (P i).A)^(d^(p*s))=phaseAngle Base.A)
    {a₀ η₀:ℝ}(hRef:G.Es.k a₀=η₀)
    (hZero:Tendsto (G.source.theta∘completedRay hd c (P ⟨0,by omega⟩).A (P ⟨0,by omega⟩).x)
      (𝓝[>] (0:ℝ)) (𝓝 (R₀.axisPhase a₀)))
    {J:ℂ→ℂ}(Jm:MapsTo J (S D.h) (S C.h))(Je:∀z∈S D.h,C.P (J z)=D.P z)
    {g ξ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ioo (0:ℝ) 1,ξ t∈S D.h∧g t=J (ξ t))
    {η:ℝ}(hη:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    {v:ℂ}(hv:v∈E)(hg0:g 0∈S C.h)(hV:C.P (g 0)=A.H v)
    (hNear:|G.ν η-G.ν η₀|≤(18:ℝ)):
    v∈closure W.reg:=by
  obtain ⟨a,ha,hRet,hBand⟩:=actual_exact_physical_integer_window_band
    (M:=18) hc (by omega) (by omega) hEc hEG hBc hBG G.I.openU G.I.containsK
      G.source G.target R₀ R₁ G.ret Base hBase P W hPI hP hPW hW hMat hAO hA1 hRight hLeft hPower
  have hPhase:R₀.axisPhase a=R₀.axisPhase a₀:=tendsto_nhds_unique ha hZero
  have hBand':∀x:ℝ,|G.ret.ν x-G.ret.ν a₀|≤(18:ℝ)→
      ∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (R₀.axisPhase x))→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),G.source.phi (w t)∈W.reg:=
    actual_window_band_shift_anchor G.source G.target R₀ G.ret hPhase hBand
  apply actual_H4_physical_terminal_behind_window_low A G.I.openU hEc G.I.containsK G.I.subU
    C D G.source Rnew R₀ G.Es Jm Je gc hg hη hv hg0 hV hRef hNear
  intro x hx
  have hx':|G.ret.ν x-G.ret.ν a₀|≤(18:ℝ):=by
    rw [G.calibrate,G.calibrate] at hx
    exact (actual_integer_band_under_real_degree_one G.Et.km G.Et.kp (G.ret.ν x) (G.ret.ν a₀) 18).mp hx
  exact hBand' x hx'

end GeneralMultibrot.ActualDLRealAttachment
