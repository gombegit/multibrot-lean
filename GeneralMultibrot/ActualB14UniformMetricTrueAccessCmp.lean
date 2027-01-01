/- Exact consumer of the split B14 Side: the uniform metric
comparison built from Side's τ/σ and metric reference classes
need only match Eaux. The one original comparison F matches
both E and Eaux. The actual finite critical-orbit meridian
upgrade converts each uniform map to the true E classes,
preserving its original distortion, exterior, and orbit marks.
No Eaux_step is required. -/
module
public import GeneralMultibrot.ActualB14GeneralSideInterface
public import GeneralMultibrot.ActualB13CriticalOrbitPrefixTrueEUpgrade
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

/-- Metric-side output of the uniform quasiconformal gluing
theorem, with one actual distortion bound K for all depths.
This is a stated separate geometric target, not assumed as a
consequence of nonuniform Cmp. -/
def ActualUniformMetricReferenceComparison {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l:ℕ}
    {r Λ R C δ:ℝ}(S:ActualGeneralSide hd a p l r Λ R C δ)
    (T:ActualGeneralSide hd b p l r Λ R C δ):Prop:=
  ∃K:ℝ,1≤K∧∀j:ℕ,∃J:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic J β∧β.K≤K∧NoWanderingDomains.SensePreserving J∧
    (∀t≥δ,∀A:ℝ,J (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A))∧
    (∀k<p (l*j+1),J (actualSideMark d a k)=actualSideMark d b k)∧
    ∀k<p (l*j+1),Lnd (finitePostcritical d b (p (l*j+1)))ᶜ (J∘S.Eaux j k) (T.Eaux j k)

/-- The same uniform metric maps now respect the actual true
forward families, in their literal own-prefix complements. -/
def ActualUniformTrueAccessComparison {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l:ℕ}
    {r Λ R C δ:ℝ}(S:ActualGeneralSide hd a p l r Λ R C δ)
    (T:ActualGeneralSide hd b p l r Λ R C δ):Prop:=
  ∃K:ℝ,1≤K∧∀j:ℕ,∃J:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic J β∧β.K≤K∧NoWanderingDomains.SensePreserving J∧
    (∀t≥δ,∀A:ℝ,J (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A))∧
    (∀k<p (l*j+1),J (actualSideMark d a k)=actualSideMark d b k)∧
    ∀k<p (l*j+1),Lnd (finitePostcritical d b (p (l*j+1)))ᶜ (J∘S.E j k) (T.E j k)

theorem actual_uniform_metric_reference_upgrade
    {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l:ℕ}{r Λ R C δ:ℝ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hδ:0<δ)
    (S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)
    (hCmp:ActualGeneralCmp S T)(hUniform:ActualUniformMetricReferenceComparison S T):
    ActualUniformTrueAccessComparison S T:=by
  obtain ⟨K,hK,hAll⟩:=hUniform
  refine ⟨K,hK,?_⟩
  intro j
  obtain ⟨J,β,hJ,hJK,hJo,hJext,hJm,hJaux⟩:=hAll j
  obtain ⟨F,hF,hFext,hFm,hFC⟩:=hCmp j
  refine ⟨J,β,hJ,hJK,hJo,hJext,hJm,?_⟩
  let M:=p (l*j+1)
  have hFMark(k:ℕ)(hk:k∈Icc (1:ℕ) M):F (criticalOrbit d a k)=criticalOrbit d b k:=by
    have h:=hFm (k-1) (by have e:=hk.1;have e':=hk.2;omega)
    simpa[actualSideMark,Nat.sub_add_cancel hk.1] using h
  have hJMark(k:ℕ)(hk:k∈Icc (1:ℕ) M):J (criticalOrbit d a k)=criticalOrbit d b k:=by
    have h:=hJm (k-1) (by have e:=hk.1;have e':=hk.2;omega)
    simpa[actualSideMark,Nat.sub_add_cancel hk.1] using h
  have hG(k:ℕ)(hk:k∈Icc (1:ℕ) M):
      LandedPath (finitePostcritical d a M)ᶜ
        (directPhysicalStrip hd a ((d:ℝ)^(k-1)*δ,0)) (criticalOrbit d a k) (S.Eaux j (k-1)):=by
    have h:=S.Eaux_pth j (k-1) (by have e:=hk.1;have e':=hk.2;omega)
    simpa[actualSideStart,actualSideMark,Nat.sub_add_cancel hk.1] using h
  have hE(k:ℕ)(hk:k∈Icc (1:ℕ) M):
      LandedPath (finitePostcritical d a M)ᶜ
        (directPhysicalStrip hd a ((d:ℝ)^(k-1)*δ,0)) (criticalOrbit d a k) (S.E j (k-1)):=by
    have h:=S.E_pth j (k-1) (by have e:=hk.1;have e':=hk.2;omega)
    simpa[actualSideStart,actualSideMark,Nat.sub_add_cancel hk.1] using h
  have hFRef(k:ℕ)(hk:k∈Icc (1:ℕ) M):
      Lnd (finitePostcritical d b M)ᶜ (F∘S.Eaux j (k-1)) (T.Eaux j (k-1)):=
    (hFC j le_rfl (k-1) (by have e:=hk.1;have e':=hk.2;omega)).2.1
  have hJRef(k:ℕ)(hk:k∈Icc (1:ℕ) M):
      Lnd (finitePostcritical d b M)ᶜ (J∘S.Eaux j (k-1)) (T.Eaux j (k-1)):=
    hJaux (k-1) (by have e:=hk.1;have e':=hk.2;omega)
  have hTrue(k:ℕ)(hk:k∈Icc (1:ℕ) M):
      Lnd (finitePostcritical d b M)ᶜ (F∘S.E j (k-1)) (T.E j (k-1)):=
    (hFC j le_rfl (k-1) (by have e:=hk.1;have e':=hk.2;omega)).1
  have h:=actual_critical_orbit_prefix_true_E_upgrade hd ha hb hδ F J hF.2 hJo
    hFMark hJMark hFext hJext (fun k=>S.Eaux j (k-1)) (fun k=>T.Eaux j (k-1))
    (fun k=>S.E j (k-1)) (fun k=>T.E j (k-1)) hG hE hFRef hJRef hTrue
  intro k hk
  have h1:k+1∈Icc (1:ℕ) M:=⟨by omega,by omega⟩
  simpa only[Nat.add_sub_cancel] using h (k+1) h1

end GeneralMultibrot.ActualNormalizedFilledEnd
