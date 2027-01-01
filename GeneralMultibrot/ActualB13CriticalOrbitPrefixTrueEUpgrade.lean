/- Actual B14 consumer adapter for one depth's own prefix.
The E_step family is not changed. F matches it by the true
original registry; the uniform metric map J instead matches
the auxiliary recursive access family. Both maps send the
same literal finite critical orbit and share the actual
Böttcher exterior. Every mark is an actual distinct orbit
point (RepellingInfinite). The finite-landed-family theorem
then upgrades J to the true forward E classes at this depth. -/
module
public import GeneralMultibrot.ActualB13CalibratedOuterFamilyUpgrade
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_critical_orbit_prefix_range {d M:ℕ}{c:ℂ}:
    range (fun i:Fin M=>criticalOrbit d c (i.val+1))=finitePostcritical d c M:=by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val+1,⟨by omega,by omega⟩,rfl⟩
  · rintro ⟨k,⟨hk,hkM⟩,rfl⟩
    refine ⟨⟨k-1,by omega⟩,?_⟩
    exact congrArg (criticalOrbit d c) (show k-1+1=k by omega)

theorem actual_critical_orbit_prefix_true_E_upgrade
    {d M:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {δ:ℝ}(hδ:0<δ)(F J:ℂ≃ₜℂ)
    (hF:NoWanderingDomains.SensePreserving F)(hJ:NoWanderingDomains.SensePreserving J)
    (hFM:∀k∈Icc (1:ℕ) M,F (criticalOrbit d a k)=criticalOrbit d b k)
    (hJM:∀k∈Icc (1:ℕ) M,J (criticalOrbit d a k)=criticalOrbit d b k)
    (hFo:∀t≥δ,∀θ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hJo:∀t≥δ,∀θ,J (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (g g' e e':ℕ→ℝ→ℂ)
    (hG:∀k∈Icc (1:ℕ) M,LandedPath (finitePostcritical d a M)ᶜ
      (directPhysicalStrip hd a ((d:ℝ)^(k-1)*δ,0)) (criticalOrbit d a k) (g k))
    (hE:∀k∈Icc (1:ℕ) M,LandedPath (finitePostcritical d a M)ᶜ
      (directPhysicalStrip hd a ((d:ℝ)^(k-1)*δ,0)) (criticalOrbit d a k) (e k))
    (hRefF:∀k∈Icc (1:ℕ) M,Lnd (finitePostcritical d b M)ᶜ (F∘g k) (g' k))
    (hRefJ:∀k∈Icc (1:ℕ) M,Lnd (finitePostcritical d b M)ᶜ (J∘g k) (g' k))
    (hTrueF:∀k∈Icc (1:ℕ) M,Lnd (finitePostcritical d b M)ᶜ (F∘e k) (e' k)):
    ∀k∈Icc (1:ℕ) M,Lnd (finitePostcritical d b M)ᶜ (J∘e k) (e' k):=by
  let x:Fin M→ℂ:=fun i=>criticalOrbit d a (i.val+1)
  let y:Fin M→ℂ:=fun i=>criticalOrbit d b (i.val+1)
  have hx:range x=finitePostcritical d a M:=actual_critical_orbit_prefix_range
  have hy:range y=finitePostcritical d b M:=actual_critical_orbit_prefix_range
  have hXi:Injective x:=by
    intro i j h
    have e:=ha.2.2 h
    exact Fin.ext (by omega)
  have hYi:Injective y:=by
    intro i j h
    have e:=hb.2.2 h
    exact Fin.ext (by omega)
  have hk(i:Fin M):i.val+1∈Icc (1:ℕ) M:=⟨by omega,by omega⟩
  have hFx(i:Fin M):F (x i)=y i:=hFM _ (hk i)
  have hJx(i:Fin M):J (x i)=y i:=hJM _ (hk i)
  let p:=directPhysicalStrip hd a (δ,0)
  let p':=directPhysicalStrip hd b (δ,0)
  have hBase{c:ℂ}(hc:c∈multibrotSet d):directPhysicalStrip hd c (δ,0)∉finitePostcritical d c M:=by
    intro hz
    have he:=greenPotential_zero_of_mem_filled hd
      (actual_positive_postcritical_in_filled hd hc (finitePostcritical_subset_positive d c M hz))
    rw[directPhysicalStrip_green hd hc hδ] at he
    exact hδ.ne' he
  have hp:p∉range x:=by rw[hx];exact hBase ha.1
  have hp':p'∉range y:=by rw[hy];exact hBase hb.1
  have hMapF:MapsTo F (range x)ᶜ (range y)ᶜ:=by
    intro z hz
    rintro ⟨i,hi⟩
    exact hz ⟨i,F.injective ((hFx i).trans hi)⟩
  have hMapJ:MapsTo J (range x)ᶜ (range y)ᶜ:=by
    intro z hz
    rintro ⟨i,hi⟩
    exact hz ⟨i,J.injective ((hJx i).trans hi)⟩
  let F₀:BasedComplementMap (range x)ᶜ (range y)ᶜ ⟨p,hp⟩ ⟨p',hp'⟩:=
    ⟨F,F.continuous,hMapF,hFo δ le_rfl 0⟩
  let J₀:BasedComplementMap (range x)ᶜ (range y)ᶜ ⟨p,hp⟩ ⟨p',hp'⟩:=
    ⟨J,J.continuous,hMapJ,hJo δ le_rfl 0⟩
  let H:Fin M→ℝ:=fun i=>(d:ℝ)^i.val*δ
  have hH(i:Fin M):δ≤H i:=by
    have hD:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact le_mul_of_one_le_left hδ.le (one_le_pow₀ hD)
  have hG'(i:Fin M):LandedPath (range x)ᶜ (directPhysicalStrip hd a (H i,0)) (x i) (g (i.val+1)):=by
    rw[hx]
    simpa only[H,x,Nat.add_sub_cancel] using hG _ (hk i)
  have hE'(i:Fin M):LandedPath (range x)ᶜ (directPhysicalStrip hd a (H i,0)) (x i) (e (i.val+1)):=by
    rw[hx]
    simpa only[H,x,Nat.add_sub_cancel] using hE _ (hk i)
  have hRef(i:Fin M):Lnd (range y)ᶜ (F₀.F∘g (i.val+1)) (J₀.F∘g (i.val+1)):=by
    change Lnd (range y)ᶜ (F∘g (i.val+1)) (J∘g (i.val+1))
    rw[hy]
    exact (hRefF _ (hk i)).trans (hRefJ _ (hk i)).symm
  have hTrue(i:Fin M):Lnd (range y)ᶜ (F₀.F∘e (i.val+1)) (e' (i.val+1)):=by
    change Lnd (range y)ᶜ (F∘e (i.val+1)) (e' (i.val+1))
    rw[hy]
    exact hTrueF _ (hk i)
  have h:=actual_calibrated_outer_family_upgrade hd ha.1 hb.1 x y hXi hYi hx hy hδ le_rfl H
    (fun _=>0) hH hp hp' F₀ J₀ hF hJ hFx hJx hFo hJo
    (fun i=>g (i.val+1)) (fun i=>e (i.val+1)) (fun i=>e' (i.val+1)) hG' hE' hRef hTrue
  rintro k ⟨hk₀,hk₁⟩
  let i:Fin M:=⟨k-1,by omega⟩
  have hi:i.val+1=k:=by dsimp[i];omega
  simpa only[hy,J₀,hi] using h i

end GeneralMultibrot.ActualNormalizedFilledEnd
