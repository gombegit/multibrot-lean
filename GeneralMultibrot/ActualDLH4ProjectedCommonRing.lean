/-
Actual lagged H4 comparison to the common ORIGINAL physical
one-hole ring. Unlike an unlagged H4, the target canonical end
lives on a sewn cap; its physical projection σ is a genuine
local immersion, not necessarily id. End transports compose
with the exact real marked lower limits. Both the original
target and the earlier complete projected prefix have the same
physical projection. Source recovery, kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLH4CommonRingPrefix
public import GeneralMultibrot.ActualDLDoubleSewnCompleteEndpoints
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- Exact composition of genuine peripheral transports, including
the actual real-coordinate marks. It need not be a physical global
inverse or a proper covering. -/
def composeActualEndTransport {P Q A f g:ℂ→ℂ}{h k l:ℝ}
    (E:EndTransport P Q f h k)(D:EndTransport Q A g k l):
    EndTransport P A (g∘f) h l where
  T:=D.T∘E.T
  k:=D.k∘E.k
  d:=D.d.comp E.d E.m
  m:=D.m.comp E.m
  c:=fun z hz=>by
    change A (D.T (E.T z))=g (f (P z))
    rw [D.c _ (E.m hz),E.c _ hz]
  per:=fun z hz=>by
    change D.T (E.T (z+1))=D.T (E.T z)+1
    rw [E.per _ hz,D.per _ (E.m hz)]
  kc:=D.kc.comp E.kc
  km:=D.km.comp E.km
  ks:=D.ks.comp E.ks
  kp:=fun x=>by change D.k (E.k (x+1))=D.k (E.k x)+1;rw[E.kp,D.kp]
  low:=fun x=>by
    change Tendsto (D.T∘E.T) (𝓝[S h] (x:ℂ)) (𝓝 (D.k (E.k x):ℂ))
    exact (D.low (E.k x)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨E.low x,eventually_mem_nhdsWithin.mono E.m⟩)

theorem actual_H4_canonical_sewn_to_original_ring {Y₀ K₀ V B Y:Set ℂ}
    (A:FilledEnd Y₀ K₀)(hYK:Disjoint Y₀ K₀)(hBK:B⊆K₀)
    (hYV:Y₀⊆V)(hKV:K₀⊆V)
    (As:RingCoordinates A.D (A.H ''B))(Ao:RingCoordinates V B)
    {θ P:ℂ→ℂ}{h:ℝ}
    (U:UniversalEnd Y (𝓝ˢ (A.H ''B)) θ P h)(hY:Y⊆A.D\A.H ''B):
    Nonempty (EndTransport P Ao.P A.Q h Ao.h):=by
  obtain ⟨E⟩:=actual_H4_canonical_to_physical_ring U As hY
  obtain ⟨D⟩:=actual_H4_filled_to_physical_ring A hYK hBK hYV hKV As Ao
  simpa [Function.comp_def] using (show Nonempty (EndTransport P Ao.P (A.Q∘id) h Ao.h) from
    ⟨composeActualEndTransport E D⟩)

/-- Projected version of the checked physical old-prefix
calibration. Both physical projections (ρ for original prior
source, σ for lagged selected target) go to the same genuine
one-hole ring. The lower mark is tied to the exact original
x+1, and the full terminal mixed contact is recovered from
the same earlier projected prefix. -/
theorem actual_H4_prefix_from_projected_common_ring {κ:Type*}
    {Y:Set ℂ}{N:κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}{HT:Sys Y N Q k}{b:Arc Q k}
    (M:MarkedFlower HT b){U K T V B:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (Ao:RingCoordinates V B){rho sigma:ℂ→ℂ}
    (Es:EndTransport A.P Ao.P rho A.h Ao.h)
    (Eg:EndTransport (Q b.e) Ao.P sigma (k b.e) Ao.h)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {x s:ℝ}(hx:x∈Ioo 0 (M.R.W-2))(hs:s∈Ipar)
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hq:q∈T)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    (hPhys:∀t∈Ipar,rho (Γ.extend t)=sigma (Q b.e (M.R.Φ (linePt x (s*t)+1)))):
    ∃u v:ℝ,M.lower u=x+1∧Es.k v=Eg.k u∧
      ∃g:ℝ→ℂ,Continuous g∧DifferentiableOn ℝ g Ipar∧MapsTo g Ipar (S A.h)∧
      (∀t∈Ipar,A.P (g t)=Γ.extend t)∧g 0=(v:ℂ)∧
      ∃y:ℝ,MixedContactLabel (T:=T) A RA y (g 1):=by
  obtain ⟨u,hu,hL⟩:=actual_marked_lower_at_rect_position M
    (show x+1∈Ioo 0 M.R.W from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  let ζ:ℝ→ℂ:=fun t=>M.R.Φ (linePt x (s*t)+1)
  have ζm:MapsTo ζ Ipar (S (k b.e)):=by
    intro t ht
    apply M.R.q.m
    have hst:s*t∈Ipar:=⟨mul_pos hs.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hs.1).trans_le (by simpa using hs.2.le)⟩
    change (linePt x (s*t)+1).re∈Ioo 0 M.R.W∧(linePt x (s*t)+1).im∈Ipar
    simpa [linePt] using And.intro (show x+1∈Ioo 0 M.R.W from ⟨by linarith [hx.1],by linarith [hx.2]⟩) hst
  have ζL:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S (k b.e)] (u:ℂ)):=by
    apply (hL.comp (actual_positive_scale_lower_nhds hs.1)).congr
    intro t
    dsimp [ζ]
    congr 1
    simp [linePt]
    ring
  have hEL:Tendsto (Eg.T∘ζ) (𝓝[>] (0:ℝ)) (𝓝 (Eg.k u:ℂ)):=(Eg.low u).comp ζL
  have hEphys:∀t∈Ipar,rho (Γ.extend t)=Ao.P ((Eg.T∘ζ) t):=by
    intro t ht
    change rho (Γ.extend t)=Ao.P (Eg.T (ζ t))
    rw [Eg.c _ (ζm ht)]
    exact hPhys _ ht
  obtain ⟨v,hv,hOrd⟩:=actual_H4_mark_of_open_access hU hK A RA Ao.chart.af Es Γ hp hΓ
    (Eg.m.comp ζm) hEL hEphys
  obtain ⟨g,gc,gd,gm,ge,g0,y,hy⟩:=actual_H4_pinned_complete_old_strip hU hK hTU hKT A RA hRegions Γ hp hq Γd hΓ hOrd
  exact ⟨u,v,hu,hv,g,gc,gd,gm,ge,g0,y,hy⟩


/-- Regard an actual projected end transport as a transport of
its literal physical projections. This changes no T/k fields. -/
def physicalEndTransport {P Q f:ℂ→ℂ}{h k:ℝ}
    (E:EndTransport P Q f h k):EndTransport (f∘P) Q id h k:=
  ⟨E.T,E.k,E.d,E.m,E.c,E.per,E.kc,E.km,E.ks,E.kp,E.low⟩

/-- Actual lagged canonical source/target and both sewn one-hole
rings share the SAME physical square. The canonical inclusion may
be many-to-one and its source and target are different sewn charts.
Only the genuine projection commutation is used. -/
theorem actual_H4_projected_common_ring_square {U K T V W B L:Set ℂ}
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    (Ao:RingCoordinates V B)(Do:RingCoordinates W L)
    {P Q rho pi₀ pi₁ incl:ℂ→ℂ}{h k:ℝ}
    (E₀:EndTransport Q Ao.P pi₀ k Ao.h)(E₁:EndTransport P Do.P pi₁ h Do.h)
    (Es:EndTransport A.P Ao.P rho A.h Ao.h)(Et:EndTransport D.P Do.P rho D.h Do.h)
    {Jg J ℒ:ℂ→ℂ}
    (Jgd:DifferentiableOn ℂ Jg (S h))(Jgm:MapsTo Jg (S h) (S k))
    (Jge:∀z∈S h,Q (Jg z)=incl (P z))
    (hPhys:∀z∈S h,pi₀ (incl (P z))=pi₁ (P z))
    (Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)(Jp:∀z∈S D.h,J (z+1)=J z+1)
    (ℒd:DifferentiableOn ℂ ℒ (S Do.h))(ℒm:MapsTo ℒ (S Do.h) (S Ao.h))
    (ℒe:∀z∈S Do.h,Ao.P (ℒ z)=Do.P z)(ℒp:∀z∈S Do.h,ℒ (z+1)=ℒ z+1)
    (hh:0<h):
    ∃J' ℒ':ℂ→ℂ,
      DifferentiableOn ℂ J' (S D.h)∧MapsTo J' (S D.h) (S A.h)∧
      (∀z∈S D.h,A.P (J' z)=D.P z)∧
      (∀z∈S D.h,J' (z+1)=J' z+1)∧
      DifferentiableOn ℂ ℒ' (S Do.h)∧MapsTo ℒ' (S Do.h) (S Ao.h)∧
      (∀z∈S Do.h,Ao.P (ℒ' z)=Do.P z)∧
      (∀z∈S Do.h,ℒ' (z+1)=ℒ' z+1)∧
      (∀z∈S h,E₀.T (Jg z)=ℒ' (E₁.T z))∧
      ∀z∈S D.h,Es.T (J' z)=ℒ' (Et.T z):=by
  exact actual_H4_common_physical_ring_square A D Ao Do
    (physicalEndTransport E₀) (physicalEndTransport E₁) Es Et Jgd Jgm
    (fun z hz=>by change pi₀ (Q (Jg z))=pi₁ (P z);rw[Jge _ hz,hPhys _ hz])
    Jd Jm Je Jp ℒd ℒm ℒe ℒp hh

end GeneralMultibrot.ActualDLRealAttachment
