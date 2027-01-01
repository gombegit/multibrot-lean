/- Source-only. The actual LocalStrips lower-ring clause and
true physical half-fibers determine the EXACT normalized
filled-chart point of an ordinary mark. Integer deck freedom
disappears only after passing to the annular quotient (p),
not in the universal B8 disk. In particular this identifies
the start of the filled radial terminal descent with the
literal retained oldLift, even for its prescribed shifted
argument. -/
module
public import GeneralMultibrot.ActualB8LocalStripsAssembly
public import GeneralMultibrot.ActualFilledHalfProjection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_oldLift_normalized_ordinary_half_ring_pin
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B θ C:ℝ}
    {T:Tower hd c b B}{n:ℕ}{i:Fin (T.p n)}
    (W:LocalStrips T n i θ C)
    {L:ℂ→ℂ}(hLm:MapsTo L (S θ) (S (W.A.h/2)))
    (hLproj:∀z∈S θ,W.A.P (L z)=ordinaryPx (T.φ n i) z)
    (j:Fin (T.q n)){z:ℂ}(hz:z∈S θ):
    W.p (W.oldLift j z)=W.D.ψ (W.A.J (annularExp (-I*L z))):=by
  have hh:0<W.A.h:=W.A.U.af.h_pos
  have hs:S (W.A.h/2)⊆S W.A.h:=S_mono (by linarith)
  have hPhysical:=W.oldProject j z hz
  have hOff:ordinaryPx (T.φ n i) z∉T.K n i:=by
    apply (T.exterior n i).phi_maps
    change 1<‖exp (-2*(π:ℂ)*I*z)‖
    rw[ordinaryPx_norm_arg]
    exact Real.one_lt_exp_iff.2 (by positivity [hz.1])
  rcases W.oldOwnRing j z hz with hCap|hRing
  · obtain ⟨v,hv,he⟩:=hCap
    have h:=W.A.Qcap.mapsTo hv
    change W.A.Q (W.D.φ (W.p (W.oldLift j z)))=ordinaryPx (T.φ n i) z at hPhysical
    rw[←he,W.D.left _ (W.A.CD hv)] at hPhysical
    exact False.elim (hOff (hPhysical ▸ h))
  · obtain ⟨u,hu,he⟩:=hRing
    have hJ:W.A.J (annularExp (-I*u))∈W.A.D:=
      (W.A.Jbij.mapsTo (annularExp_maps (rotate_to_vertical (hs hu)))).1
    have hJu:W.A.Q (W.A.J (annularExp (-I*u)))=W.A.P u:=by
      rw[W.A.Jproj _ (rotate_to_vertical (hs hu))]
      congr 1
      rw[←mul_assoc,mul_neg,←pow_two,I_sq]
      ring
    rw[←he,W.D.left _ hJ,hJu] at hPhysical
    have hP:W.A.P u=W.A.P (L z):=hPhysical.trans (hLproj z hz).symm
    have hu':u∈S (T.h n (T.idx n i)/2):=by rw[←W.phyH];exact hu
    have hL':L z∈S (T.h n (T.idx n i)/2):=by rw[←W.phyH];exact hLm hz
    obtain ⟨k,hk⟩:=T.physical_half_fibers n i u hu' (L z) hL' (by rwa[W.phyP] at hP)
    have hExp:annularExp (-I*L z)=annularExp (-I*u):=by
      rw[hk,show -I*(u+(k:ℂ))=(-I*u)+((-k:ℤ):ℂ)*I by push_cast;ring,
        strip_period_int (fun w _=>annularExp_period w) (rotate_to_vertical hu) (-k)]
    rw[hExp]
    exact he.symm

end GeneralMultibrot.ActualNormalizedFilledEnd
