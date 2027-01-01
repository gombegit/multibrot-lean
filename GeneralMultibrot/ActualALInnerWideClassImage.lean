/- All genuine local wide nonhop classes transport to the true
global wide inner classes of the same literal path under the
actual inclusion. No geometric representative is repicked.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALWideExactDatumImage
public import GeneralMultibrot.ActualALCoherentCoarseTimeAtlas

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.ActualFilledAccessMarkTransport (real_boundary_int_shift)
open GeneralMultibrot GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

theorem actual_AL_inner_wide_path_image {p b:ℕ}{Y Y':Set ℂ}{N N':Option (Fin p)→Filter ℂ}
    {P Q:Option (Fin p)→ℂ→ℂ}{h k:Option (Fin p)→ℝ}{J:ℂ→ℂ}
    (H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀e:Option (Fin p),e≠none→EndTransport (P e) (Q e) J (h e) (k e))
    (hfib:∀e (he:e≠none) z,z∈S (h e)→∀w∈S (h e),P e z=P e w→(E e he).T z=(E e he).T w→z=w)
    (num:Option (Fin p)→ℕ)(r r':Option (Fin p)→ℕ→ℝ)
    (hL:∀e (he:e≠none) (j:Fin b),(E e he).k (paddedLo num r e j)=paddedLo num r' e j)
    (hU:∀e (he:e≠none) (j:Fin b),(E e he).k (paddedHi num r e j)=paddedHi num r' e j)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=J (γ t))
    (c:IntrinsicClass P h b)
    (hWide:c∈ActualGlobalIntrinsicWide (paddedLo num r) (paddedHi num r))
    (hInner:InnerEssentialClass num r c)
    (hRep:actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) c γ):
    ∃c'∈ActualGlobalIntrinsicWide (b:=b) (P:=Q) (h:=k) (paddedLo num r') (paddedHi num r'),
      InnerEssentialClass num r' c'∧actualIntrinsicPathRep (paddedLo num r') (paddedHi num r') c' δ:=by
  let l:=paddedLo (b:=b) num r
  let u:=paddedHi (b:=b) num r
  let l':=paddedLo (b:=b) num r'
  let u':=paddedHi (b:=b) num r'
  cases c with
  | inl q=>
    have hZ:q∈IntrinsicWideHPClassSet (P:=P) (h:=h) l u:=by
      rcases hWide with ⟨w,hw,e⟩|⟨w,hw,e⟩
      · rwa [Sum.inl.inj e] at hw
      · cases e
    obtain ⟨D,hD,v,W,F,G,hW,hv,A⟩:=hZ
    have hDRep:actualIntrinsicPathRep l u (Sum.inl (Quotient.mk (actualSideSetoid P h b) D)) γ:=by
      rwa [hD]
    obtain ⟨β,hβ₀,hβ,y,hy,hFar⟩:=actual_AL_nontrivial_rep_exact_datum H l u D γ hDRep
    obtain ⟨D₀,hD₀,he₀,hf₀⟩:=hInner.1
    have heq:D.Equiv D₀:=Quotient.exact (hD.trans hD₀.symm)
    have he:D.arc.e≠none:=fun h=>he₀ (heq.1.symm.trans h)
    have hf:D.arc.f≠none:=fun h=>hf₀ (heq.2.1.symm.trans h)
    obtain ⟨a,ha,⟨q',hq'⟩,hIn,hRep'⟩:=actual_AL_nontrivial_wide_path_image_inner H K
      {e|e≠none} E hfib l u l' u' hL hU D he hf ⟨he,hf⟩ hv hW A γ δ hδ β hβ₀ hβ hy hFar
    exact ⟨a,ha,⟨hIn,by rw [hq'];trivial⟩,hRep'⟩
  | inr D=>
    have hZ:D∈IntrinsicWidePeripheralSet h l u:=by
      rcases hWide with ⟨w,hw,e⟩|⟨w,hw,e⟩
      · cases e
      · rwa [Sum.inr.inj e] at hw
    obtain ⟨W,F,G,hW,A⟩:=hZ
    obtain ⟨n,β,hβ₀,hβ₁,hβ⟩:=hRep
    have he:D.endId≠none:=hInner.1
    have hSep:u D.endId D.left<l D.endId D.right+D.turn∨
        u D.endId D.right+D.turn<l D.endId D.left:=hInner.2
    have hSep':u' D.endId D.left<l' D.endId D.right+D.turn∨
        u' D.endId D.right+D.turn<l' D.endId D.left:=by
      rcases hSep with ha|ha
      · left
        have he':=(E D.endId he).km ha
        rwa [real_boundary_int_shift,hL,hU] at he'
      · right
        have he':=(E D.endId he).km ha
        rwa [real_boundary_int_shift,hL,hU] at he'
    obtain ⟨hWide',hRep'⟩:=actual_peripheral_wide_path_image D (H.pos _) (K.pos _)
      (E D.endId he) l u l' u' (hL _ he) (hU _ he) hSep hW A γ δ hδ n β hβ₀ hβ₁ hβ
    exact ⟨Sum.inr D,hWide',⟨he,hSep'⟩,hRep'⟩

variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c a:ℂ}
  {T:PhysicalTower d hd E c a base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{C:CoherentTimeTower G V A₀}
  {p:ℕ}{K Mk:Fin p→Set ℂ}
  {B₀:MarkedSystem (C.A 0).D (fun i=>(C.A 0).H '' K i)}
  {num:Fin p→ℕ}{r₀:Fin p→ℕ→ℝ}(B:CoherentCoarseTimeAtlas C K Mk B₀ num r₀)

/-- The earlier true coarse time atlas gives the exact local-to-base
marked class on the same physical included curve. This applies
at every time, not merely one chosen depth or class. -/
theorem CoherentCoarseTimeAtlas.wide_image (k:ℕ){b:ℕ}
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=(C.incAt 0 k (Nat.zero_le k)).G (γ t))
    (x:IntrinsicClass (B.B k).P (B.B k).h b)
    (hWide:x∈ActualGlobalIntrinsicWide
      (paddedLo (optionMarkNum num) (optionMarkList (B.r k)))
      (paddedHi (optionMarkNum num) (optionMarkList (B.r k))))
    (hInner:InnerEssentialClass (optionMarkNum num) (optionMarkList (B.r k)) x)
    (hRep:actualIntrinsicPathRep
      (paddedLo (optionMarkNum num) (optionMarkList (B.r k)))
      (paddedHi (optionMarkNum num) (optionMarkList (B.r k))) x γ):
    ∃y∈ActualGlobalIntrinsicWide (b:=b) (P:=B₀.P) (h:=B₀.h)
      (paddedLo (optionMarkNum num) (optionMarkList r₀))
      (paddedHi (optionMarkNum num) (optionMarkList r₀)),
      InnerEssentialClass (optionMarkNum num) (optionMarkList r₀) y∧
      actualIntrinsicPathRep
        (paddedLo (optionMarkNum num) (optionMarkList r₀))
        (paddedHi (optionMarkNum num) (optionMarkList r₀)) y δ:=by
  let E:(e:Option (Fin p))→e≠none→EndTransport ((B.B k).P e) (B₀.P e)
      (C.incAt 0 k (Nat.zero_le k)).G ((B.B k).h e) (B₀.h e):=
    fun e=>match e with
    | none=>fun h=>False.elim (h rfl)
    | some i=>fun _=>B.incEnd k i
  apply actual_AL_inner_wide_path_image (B.B k).S B₀.S E
    ?_ (optionMarkNum num) (optionMarkList (B.r k)) (optionMarkList r₀) ?_ ?_ γ δ hδ x hWide hInner hRep
  · intro e he
    cases e with
    | none=>exact False.elim (he rfl)
    | some i=>exact B.fib k i
  · intro e he z
    cases e with
    | none=>exact False.elim (he rfl)
    | some i=>exact (B.padded_calibrated C K Mk B₀ k i b).1 z
  · intro e he z
    cases e with
    | none=>exact False.elim (he rfl)
    | some i=>exact (B.padded_calibrated C K Mk B₀ k i b).2 z

end GeneralMultibrot.ActualALMeasuredSelection
