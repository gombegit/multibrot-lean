/- The B10 finite piece can cross l intermediate true absolute
sectors. Retain EACH physical rank bridge and EACH deck-corrected
metric constituent. This recurses in the full positive complement;
no skipped sector is erased because its physical endpoint agrees. -/
module
public import GeneralMultibrot.ActualB13NativeOmegaRankStep
public import GeneralMultibrot.ActualB13FiniteCapChains
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3500000

def appendLiteralPath (base:ℝ→ℂ)(pieces:ℕ→ℝ→ℂ):ℕ→ℝ→ℂ
  | 0=>base
  | n+1=>join (appendLiteralPath base pieces n) (pieces n)

theorem actual_skipped_sector_literal_class_recursion
    {O:Set ℂ}{l:ℕ}
    (Φ G:ℕ→ℂ→ℂ)(a b:ℕ→ℂ)(g r β q:ℕ→ℝ→ℂ)
    (hΦc:∀m≤l,ContinuousOn (Φ m) 𝔻)(hΦm:∀m≤l,MapsTo (Φ m) 𝔻 O)
    (hGc:∀m<l,ContinuousOn (G m) 𝔻)(hGm:∀m<l,MapsTo (G m) 𝔻 𝔻)
    (hP:∀m<l,∀z∈𝔻,Φ (m+1) (G m z)=Φ m z)
    (hMetric:∀m<l,FullPath 𝔻 (a m) (b m) (g m))
    (hStart:∀m<l,G m (b m)=a (m+1))
    (hTail:∀m≤l,FullPath 𝔻 (a m) 0 (r m))
    (hBridge:∀m<l,FullPath 𝔻 (G m 0) 0 (q m))
    (hBridgeEq:∀m<l,EqOn (Φ (m+1)∘q m) (β m) I₁)
    {p:ℂ}{ω H:ℝ→ℂ}(W:FullPath O p (Φ 0 (a 0)) ω)
    (hOld:Lnd O (join ω (Φ 0∘r 0)) H):
    let Ω:=appendLiteralPath ω (fun m=>Φ m∘g m)
    let Ref:=appendLiteralPath H β
    (∀m≤l,FullPath O p (Φ m (a m)) (Ω m))∧
    ∀m≤l,Lnd O (join (Ω m) (Φ m∘r m)) (Ref m):=by
  intro Ω Ref
  have hMetricPhys(m:ℕ)(hm:m<l):FullPath O (Φ m (a m)) (Φ (m+1) (a (m+1)))
      (Φ m∘g m):=by
    have h:= (hMetric m hm).compOn (hΦc m hm.le) (hΦm m hm.le)
    have hb:b m∈𝔻:=(hMetric m hm).2.2.2 ▸ (hMetric m hm).2.1 oI
    rw[←hStart m hm,hP m hm _ hb]
    exact h
  have hΩ:∀m≤l,FullPath O p (Φ m (a m)) (Ω m):=by
    intro m
    induction m with
    | zero=>intro _;exact W
    | succ m ih=>
      intro hm
      exact (ih (by omega)).cat (hMetricPhys m (by omega))
  refine ⟨hΩ,?_⟩
  intro m
  induction m with
  | zero=>intro _;exact hOld
  | succ m ih=>
    intro hm
    have hLT:m<l:=by omega
    have hR₁:FullPath 𝔻 (G m (b m)) 0 (r (m+1)):=by
      rw[hStart m hLT]
      exact hTail (m+1) hm
    have hS:Lnd O (Ω (m+1)) (join (Ω m) (Φ m∘g m)):=
      ((hΩ m hLT.le).cat (hMetricPhys m hLT)).refl_class
    exact actual_native_omega_rank_step (hΦc m hLT.le) (hΦm m hLT.le)
      (hΦc _ hm) (hΦm _ hm) (hGc m hLT) (hGm m hLT) (hP m hLT)
      (hΩ m hLT.le) (hMetric m hLT) (hTail m hLT.le) hR₁
      (hBridge m hLT) (hBridgeEq m hLT) (ih hLT.le) hS

/-- One F on the entire finite reference chain transports all exact
constituent classes with their own chosen ranks and common endpoints.
The target model chain is also ordered; no winding sum substitutes
for the nonabelian relative classes. -/
theorem actual_literal_reference_chain_transport
    {O':Set ℂ}{l:ℕ}(F:ℂ→ℂ)(H H':ℝ→ℂ)(β β':ℕ→ℝ→ℂ)
    (hBase:Lnd O' (F∘H) H')
    (hStep:∀m<l,Lnd O' (F∘β m) (β' m))
    (hJoins:∀m<l,(appendLiteralPath H β m) 1=β m 0):
    ∀m≤l,Lnd O' (F∘appendLiteralPath H β m) (appendLiteralPath H' β' m):=by
  intro m
  induction m with
  | zero=>intro _;exact hBase
  | succ m ih=>
    intro hm
    have hLT:m<l:=by omega
    change Lnd O' (F∘join (appendLiteralPath H β m) (β m))
      (join (appendLiteralPath H' β' m) (β' m))
    rw[comp_join_eq]
    apply (ih hLT.le).cat (hStep m hLT)
    exact congrArg F (hJoins m hLT)

end GeneralMultibrot.ActualNormalizedFilledEnd
