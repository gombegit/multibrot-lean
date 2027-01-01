/- Literal finite native Ω chain. Each prescribed metric bridge
starts at the previous *corrected* marked lift; all bounded
horizontal corrections remain in τ. The exact β child lift
permits class recursion without identifying different ray lines
having merely equal endpoints. -/
module
public import GeneralMultibrot.ActualB13NativeOmegaRankStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻" => ball (0:ℂ) 1
local notation "I₁" => Icc (0:ℝ) 1
set_option maxHeartbeats 4000000

def actualOmegaChain (Φ:ℕ→ℂ→ℂ)(τ:ℕ→ℝ→ℂ)(ω₀:ℝ→ℂ):ℕ→ℝ→ℂ
  | 0=>ω₀
  | m+1=>join (actualOmegaChain Φ τ ω₀ m) (Φ m∘τ m)

def actualRankReferenceChain (β:ℕ→ℝ→ℂ)(H₀:ℝ→ℂ):ℕ→ℝ→ℂ
  | 0=>H₀
  | m+1=>join (actualRankReferenceChain β H₀ m) (β m)

theorem actual_finite_native_omega_recursion
    {O:Set ℂ}{Φ G:ℕ→ℂ→ℂ}{a b:ℕ→ℂ}
    {τ q rβ β:ℕ→ℝ→ℂ}{p:ℂ}{ω₀ H₀:ℝ→ℂ}{l:ℕ}
    (hΦc:∀m≤l,ContinuousOn (Φ m) 𝔻)
    (hΦm:∀m≤l,MapsTo (Φ m) 𝔻 O)
    (hGc:∀m<l,ContinuousOn (G m) 𝔻)
    (hGm:∀m<l,MapsTo (G m) 𝔻 𝔻)
    (hPhys:∀m<l,∀z∈𝔻,Φ (m+1) (G m z)=Φ m z)
    (hPin:∀m<l,a (m+1)=G m (b m))
    (hTau:∀m<l,FullPath 𝔻 (a m) (b m) (τ m))
    (hTail:∀m≤l,FullPath 𝔻 (a m) 0 (q m))
    (hBeta:∀m<l,FullPath 𝔻 (G m 0) 0 (rβ m)∧
      EqOn (Φ (m+1)∘rβ m) (β m) I₁)
    (hOmega0:FullPath O p (Φ 0 (a 0)) ω₀)
    (hClass0:Lnd O (join ω₀ (Φ 0∘q 0)) H₀):
    ∀m≤l,
      FullPath O p (Φ m (a m)) (actualOmegaChain Φ τ ω₀ m)∧
      Lnd O (join (actualOmegaChain Φ τ ω₀ m) (Φ m∘q m))
        (actualRankReferenceChain β H₀ m):=by
  intro m
  induction m with
  | zero =>
      intro _
      exact ⟨hOmega0,hClass0⟩
  | succ m ih =>
      intro hm
      have hm':m<l:=by omega
      obtain ⟨hOmega,hClass⟩:=ih (by omega)
      let ω:=actualOmegaChain Φ τ ω₀ m
      let ω':=join ω (Φ m∘τ m)
      have hTauP:FullPath O (Φ m (a m)) (Φ m (b m)) (Φ m∘τ m):=
        (hTau m hm').compOn (hΦc m hm'.le) (hΦm m hm'.le)
      have hb:b m∈𝔻:=(hTau m hm').2.2.2 ▸ (hTau m hm').2.1 oI
      have hEndpoint:Φ (m+1) (a (m+1))=Φ m (b m):=by
        rw[hPin m hm',hPhys m hm' _ hb]
      have hOmega':FullPath O p (Φ (m+1) (a (m+1))) ω':=by
        rw[hEndpoint]
        exact hOmega.cat hTauP
      have hNext:FullPath 𝔻 (G m (b m)) 0 (q (m+1)):=by
        rw[←hPin m hm'];exact hTail (m+1) hm
      obtain ⟨hRβ,hβ⟩:=hBeta m hm'
      have hStep:=actual_native_omega_rank_step
        (hΦc m hm'.le) (hΦm m hm'.le) (hΦc (m+1) hm) (hΦm (m+1) hm)
        (hGc m hm') (hGm m hm') (hPhys m hm')
        hOmega (hTau m hm') (hTail m hm'.le) hNext hRβ hβ hClass
        (hOmega.cat hTauP).refl_class
      exact ⟨hOmega',hStep⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
