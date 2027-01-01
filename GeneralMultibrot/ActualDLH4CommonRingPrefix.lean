/- Literal retained original canonical core vertical and its
actual complete sewn prefix, through the common physical
one-hole annulus. The initial old label is exactly calibrated
by the original canonical real mark. The actual full smooth
prefix and its mixed terminal label are retained. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualDLH4InitialMark
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_prefix_from_common_physical_ring {κ:Type*}
    {Y:Set ℂ}{N:κ → Filter ℂ}{Q:κ → ℂ → ℂ}{k:κ → ℝ}{HT:Sys Y N Q k}{b:Arc Q k}
    (M:MarkedFlower HT b){U K T V B:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (Ao:RingCoordinates V B){rho:ℂ → ℂ}
    (Es:EndTransport A.P Ao.P rho A.h Ao.h)
    (Eg:EndTransport (Q b.e) Ao.P id (k b.e) Ao.h)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {x s:ℝ}(hx:x∈Ioo 0 (M.R.W-2))(hs:s∈Ipar)
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hq:q∈T)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    (hPhys:∀t∈Ipar,rho (Γ.extend t)=Q b.e (M.R.Φ (linePt x (s*t)+1))):
    ∃u v:ℝ,M.lower u=x+1 ∧ Es.k v=Eg.k u∧
      ∃g:ℝ → ℂ,Continuous g ∧ DifferentiableOn ℝ g Ipar ∧ MapsTo g Ipar (S A.h)∧
      (∀t∈Ipar,A.P (g t)=Γ.extend t) ∧ g 0=(v:ℂ)∧
      ∃y:ℝ,MixedContactLabel (T:=T) A RA y (g 1):=by
  obtain ⟨u,hu,hL⟩:=actual_marked_lower_at_rect_position M
    (show x+1∈Ioo 0 M.R.W from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  let ζ:ℝ → ℂ:=fun t=>M.R.Φ (linePt x (s*t)+1)
  have ζm:MapsTo ζ Ipar (S (k b.e)):=by
    intro t ht;apply M.R.q.m
    have hst:s*t∈Ipar:=⟨mul_pos hs.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hs.1).trans_le (by simpa using hs.2.le)⟩
    change (linePt x (s*t)+1).re∈Ioo 0 M.R.W ∧ (linePt x (s*t)+1).im∈Ipar
    simpa [linePt] using And.intro (show x+1∈Ioo 0 M.R.W from ⟨by linarith [hx.1],by linarith [hx.2]⟩) hst
  have ζL:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S (k b.e)] (u:ℂ)):=by
    apply (hL.comp (actual_positive_scale_lower_nhds hs.1)).congr
    intro t;dsimp [ζ];congr 1;simp [linePt];ring
  have hEL:Tendsto (Eg.T∘ζ) (𝓝[>] (0:ℝ)) (𝓝 (Eg.k u:ℂ)):=(Eg.low u).comp ζL
  have hEphys:∀t∈Ipar,rho (Γ.extend t)=Ao.P ((Eg.T∘ζ) t):=by
    intro t ht
    change rho (Γ.extend t)=Ao.P (Eg.T (ζ t))
    rw [Eg.c _ (ζm ht),id_eq]
    exact hPhys _ ht
  obtain ⟨v,hv,hOrd⟩:=actual_H4_mark_of_open_access hU hK A RA Ao.chart.af Es Γ hp hΓ
    (Eg.m.comp ζm) hEL hEphys
  obtain ⟨g,gc,gd,gm,ge,g0,y,hy⟩:=actual_H4_pinned_complete_old_strip hU hK hTU hKT A RA hRegions Γ hp hq Γd hΓ hOrd
  exact ⟨u,v,hu,hv,g,gc,gd,gm,ge,g0,y,hy⟩

end GeneralMultibrot.ActualDLRealAttachment
