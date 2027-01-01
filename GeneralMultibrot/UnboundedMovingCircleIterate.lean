/- Actual finite-return iterate in the moving critical-value
Blaschke chart: joint continuous values and derivatives at
every circle point, and no exterior-to-interior crossing locally. -/
module
public import GeneralMultibrot.UnboundedMovingCircleReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
set_option maxHeartbeats 1700000

def Family.iterateDer {d p:ℕ}{H:Set ℂ}(F:Family d p H)(s:H)(z:ℂ):ℕ→ℂ
  | 0=>1
  | q+1=>F.returnDer s ((F.returnMap s)^[q] z)*F.iterateDer s z q

theorem Family.iterate_joint_local {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)
    (s:H) {z:ℂ} (hz:‖z‖=1) (q:ℕ):
    ContinuousAt (fun p:H × ℂ =>(F.returnMap p.1)^[q] p.2) (s,z) ∧
    ContinuousAt (fun p:H × ℂ =>F.iterateDer p.1 p.2 q) (s,z) ∧
    ∀ᶠ p in 𝓝 (s,z),HasDerivAt ((F.returnMap p.1)^[q]) (F.iterateDer p.1 p.2 q) p.2 ∧
      (1<‖p.2‖→1<‖(F.returnMap p.1)^[q] p.2‖) := by
  induction q with
  | zero=>refine ⟨by simpa using continuous_snd.continuousAt (x:=(s,z)),by simpa only [Family.iterateDer] using (continuousAt_const : ContinuousAt (fun _ : H × ℂ=>(1:ℂ)) (s,z)),?_⟩
          exact Eventually.of_forall fun p=>by simp [Family.iterateDer,hasDerivAt_id]
  | succ q ih=>
    obtain ⟨hG,hD,hE⟩:=ih
    let J:H × ℂ→H × ℂ:=fun p=>(p.1,(F.returnMap p.1)^[q] p.2)
    let G:H × ℂ→ℂ:=fun p=>F.returnMap p.1 p.2
    let D:H × ℂ→ℂ:=fun p=>F.returnDer p.1 p.2
    have hJ:ContinuousAt J (s,z):=continuous_fst.continuousAt.prodMk hG
    have hZ:‖(J (s,z)).2‖=1:=F.circle_iterate s hz q
    obtain ⟨hGC,hDC,hEC⟩:=F.return_joint_local hd (J (s,z)).1 hZ
    have hGJ:ContinuousAt G (J (s,z)):=hGC
    have hDJ:ContinuousAt D (J (s,z)):=hDC
    have hGG:ContinuousAt (G ∘ J) (s,z):=hGJ.comp hJ
    have hDD:ContinuousAt (D ∘ J) (s,z):=hDJ.comp hJ
    have hGid:(fun p:H × ℂ =>(F.returnMap p.1)^[q+1] p.2)=G ∘ J:=by
      funext p
      rw [iterate_succ_apply']
      rfl
    have hDid:(fun p:H × ℂ =>F.iterateDer p.1 p.2 (q+1))=(fun p:H × ℂ =>(D ∘ J) p*F.iterateDer p.1 p.2 q):=by
      funext p
      rfl
    refine ⟨hGid ▸ hGG,hDid ▸ hDD.mul hD,?_⟩
    filter_upwards [hE,hJ.tendsto.eventually hEC] with p hp hq'
    have hDnew:=hq'.1.comp p.2 hp.1
    constructor
    · rw [iterate_succ',Family.iterateDer]
      exact hDnew
    · intro hx
      rw [iterate_succ_apply']
      exact hq'.2 (hp.2 hx)

end GeneralMultibrot.CriticalValueBlaschkeMotion
