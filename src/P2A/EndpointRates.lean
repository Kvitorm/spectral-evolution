import P2A.FastRecurrence
import P2A.CycleRemoval

/-! # Growth by terminal vertex

The comparison and its attaining cycle are inputs. A cycle of weight c
and k edges has reciprocal mean k/c. Walk scores count the initial visit.
-/

namespace P2A.EndpointRates
open P2A.BudgetWalk P2A.CycleRemoval P2A.FastRecurrence

universe u
variable {V : Type u} {w : V → V → Option ℕ} {p q : ℕ} {z a : V}

def Reach (w : V → V → Option ℕ) (z a : V) : Prop :=
  ∃ xs c, Trace w z xs a c

def Comparison (w : V → V → Option ℕ) (p q : ℕ) : Prop :=
  ∀ z c k, Simple w z c k → q*k ≤ p*c

def Attains (w : V → V → Option ℕ) (p q : ℕ) (z : V) : Prop :=
  ∃ c k, Simple w z c k ∧ q*k = p*c

def fastSet (w : V → V → Option ℕ) (p q : ℕ) : Set V :=
  {a | ∃ z, Attains w p q z ∧ Reach w z a}

theorem base_fast (hit : Attains w p q z) : z ∈ fastSet w p q :=
  ⟨z,hit,[],0,rfl,rfl⟩

theorem inhabited (hit : ∃ z, Attains w p q z) : (fastSet w p q).Nonempty := by
  obtain ⟨z,hz⟩ := hit
  exact ⟨z,base_fast hz⟩

variable [Fintype V] {rank : V → Fin (Fintype.card V)}

theorem endpoint_upper (up : Ranked w rank) (cmp : Comparison w p q) (a : V) (T : ℕ) :
    q * Ba w a T ≤ q * Fintype.card V + p*T := by
  obtain ⟨_,_,path,le⟩ := (end_spec w rank up a T).1
  exact (walk_bound w p q cmp path).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left p le) _)

/-! ## A. Reserve the terminal path and repeat the cycle -/

theorem cycle_data (up : Ranked w rank) {c k : ℕ} (h : Simple w z c k) :
    Walk w z z c (k+1) ∧ 0 < c := by
  obtain ⟨xs,tr,_,pos,rfl⟩ := h
  have cycle : Walk w z z c (xs.length+1) := (walk_iff w).mpr ⟨xs,tr,rfl⟩
  exact ⟨cycle,closed_positive w rank up cycle (by omega)⟩

theorem repeat_exit (up : Ranked w rank) {c k e T : ℕ} {xs : List V}
    (cyc : Simple w z c k) (exitPath : Trace w z xs a e) (fit : e ≤ T) :
    1 + k*((T-e)/c) + xs.length ≤ Ba w a T := by
  have walk := follow w (copies w (cycle_data up cyc).1 ((T-e)/c)) exitPath
  refine (end_spec w rank up a T).2 _ ⟨z,_,walk,?_⟩
  have paid := Nat.mul_div_le (T-e) c
  omega

theorem lower_at (up : Ranked w rank) {c k e T : ℕ} {xs : List V}
    (cyc : Simple w z c k) (eq : q*k = p*c)
    (exitPath : Trace w z xs a e) (fit : e ≤ T) :
    p*T ≤ q * Ba w a T + p*(e+c) := by
  let m := (T-e)/c
  have score : k*m ≤ Ba w a T := by
    have h := repeat_exit up cyc exitPath fit
    dsimp [m]
    omega
  have residue := Nat.mod_lt (T-e) (cycle_data up cyc).2
  have div := Nat.mod_add_div (T-e) c
  have le : T ≤ c*m + (e+c) := by dsimp [m]; omega
  calc
    p*T ≤ p*(c*m + (e+c)) := Nat.mul_le_mul_left _ le
    _ = q*(k*m) + p*(e+c) := by rw [Nat.mul_add,← Nat.mul_assoc,← eq,Nat.mul_assoc]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left q score) _

theorem fast_lower (up : Ranked w rank) (ha : a ∈ fastSet w p q) :
    ∃ N K : ℕ, ∀ T, N ≤ T → p*T ≤ q * Ba w a T + K := by
  obtain ⟨_,⟨c,_,cyc,eq⟩,xs,e,path⟩ := ha
  exact ⟨e,p*(e+c),fun _ fit => lower_at up cyc eq path fit⟩

/-! ## B. One threshold and one signed error bound -/

theorem uniform_lower (up : Ranked w rank) (p q : ℕ) :
    ∃ K : ℕ, ∀ a ∈ fastSet w p q, ∀ T, K ≤ T → p*T ≤ q * Ba w a T + K := by
  let Good := fun (a : V) (k : ℕ) =>
    a ∈ fastSet w p q → ∀ T, k ≤ T → p*T ≤ q * Ba w a T + k
  have each : ∀ a, ∃ m, ∀ k, m ≤ k → Good a k := by
    intro a
    by_cases ha : a ∈ fastSet w p q
    · obtain ⟨N,K,lo⟩ := fast_lower up ha
      refine ⟨N+K,?_⟩
      intro k hk _ T ht
      have bound := lo T (by omega)
      omega
    · exact ⟨0,fun _ _ h => (ha h).elim⟩
  obtain ⟨K,bound⟩ := uniform (P := Good) each
  exact ⟨K,fun a => bound K le_rfl a⟩

theorem bounded (up : Ranked w rank) (cmp : Comparison w p q) :
    ∃ N K, Bounded (fastSet w p q) (residual p q (Ba w)) N K := by
  obtain ⟨N,lo⟩ := uniform_lower up p q
  refine ⟨N,N + q * Fintype.card V,?_⟩
  intro n hn a ha
  have low := lo a ha n hn
  have high := endpoint_upper up cmp a n
  unfold residual
  simp only [← Nat.cast_mul]
  omega

/-! ## C. A strict rational gap throughout a slow backward cone -/

def ConeBound (w : V → V → Option ℕ) (a : V) (r s : ℕ) : Prop :=
  ∀ z, Reach w z a → ∀ c k, Simple w z c k → s*k ≤ r*c

omit [Fintype V] in
theorem strict_cycle (cmp : Comparison w p q) (slow : a ∉ fastSet w p q)
    (path : Reach w z a) {c k : ℕ} (cyc : Simple w z c k) :
    q*k < p*c :=
  lt_of_le_of_ne (cmp z c k cyc) (fun eq => slow ⟨z,⟨c,k,cyc,eq⟩,path⟩)

omit [Fintype V] in
theorem no_cycle_bound (none : ∀ z, Reach w z a → ∀ c k, ¬ Simple w z c k) :
    ConeBound w a 0 1 :=
  fun z path c k cyc => (none z path c k cyc).elim

theorem gap_bound (cmp : Comparison w p q) (slow : a ∉ fastSet w p q) :
    ConeBound w a (p * Fintype.card V) (q * Fintype.card V + 1) := by
  intro z path c k cyc
  have step : q*k + 1 ≤ p*c := strict_cycle cmp slow path cyc
  calc
    (q * Fintype.card V + 1)*k = q*k * Fintype.card V + k := by ring
    _ ≤ q*k * Fintype.card V + Fintype.card V :=
      Nat.add_le_add_left (simple_bound w cyc) _
    _ = (q*k + 1) * Fintype.card V := by ring
    _ ≤ p*c * Fintype.card V := Nat.mul_le_mul_right _ step
    _ = p * Fintype.card V * c := by ring

theorem cone_rate (hp : 0 < p) (cmp : Comparison w p q) (slow : a ∉ fastSet w p q) :
    ∃ r s : ℕ, 0 < s ∧ q*r < s*p ∧ ConeBound w a r s := by
  by_cases none : ∀ z, Reach w z a → ∀ c k, ¬ Simple w z c k
  · exact ⟨0,1,by decide,by simpa using hp,no_cycle_bound none⟩
  · refine ⟨p * Fintype.card V,q * Fintype.card V + 1,Nat.succ_pos _,?_,gap_bound cmp slow⟩
    rw [show (q * Fintype.card V + 1)*p = q*(p * Fintype.card V)+p by ring]
    exact Nat.lt_add_of_pos_right hp

/-! ## D. Delete with the terminal vertex fixed -/

omit [Fintype V] in
theorem delete_inside {b : V} {xs : List V} {c : ℕ}
    (tr : Trace w b xs a c) (dup : ¬ (xs ++ [a]).Nodup) :
    ∃ z d k e m, Reach w z a ∧ Simple w z d k ∧ Walk w b a e (m+1) ∧
      c = e+d ∧ xs.length = m+k ∧ 0 < k := by
  obtain ⟨z,left,mid,right,i,d,j,rfl,rfl,pre,loop,post,nd,pos⟩ :=
    split_repeat w tr dup
  refine ⟨z,d,mid.length,i+j,(left++right).length,⟨right,j,post⟩,⟨mid,loop,nd,pos,rfl⟩,
    (walk_iff w).mpr ⟨left++right,join w pre post,rfl⟩,by omega,?_,pos⟩
  simp only [List.length_append]
  omega

theorem cone_walk {b : V} {r s c n : ℕ} (rate : ConeBound w a r s)
    (walk : Walk w b a c n) :
    s*n ≤ r*c + s * Fintype.card V := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    obtain ⟨xs,tr,len⟩ := (walk_iff w).mp walk
    by_cases nd : (xs ++ [a]).Nodup
    · have le : n ≤ Fintype.card V := by simpa [len] using distinct_bound nd
      exact (Nat.mul_le_mul_left s le).trans (Nat.le_add_left _ _)
    · obtain ⟨z,d,k,e,m,path,cyc,rest,cost,size,pos⟩ := delete_inside tr nd
      have short := ih (m+1) (by omega) rest
      have charge := rate z path d k cyc
      rw [show n = m+1+k by omega,Nat.mul_add s,cost,Nat.mul_add r]
      omega

theorem cone_endpoint (up : Ranked w rank) {r s : ℕ}
    (rate : ConeBound w a r s) (T : ℕ) :
    s * Ba w a T ≤ r*T + s * Fintype.card V := by
  obtain ⟨_,_,walk,le⟩ := (end_spec w rank up a T).1
  exact (cone_walk rate walk).trans (Nat.add_le_add_right (Nat.mul_le_mul_left r le) _)

theorem slow_rates (up : Ranked w rank) (hp : 0 < p) (cmp : Comparison w p q) :
    Slow (fastSet w p q) p q (Ba w) := by
  intro a ha
  obtain ⟨r,s,pos,gap,rate⟩ := cone_rate hp cmp ha
  exact ⟨r,s,s * Fintype.card V,0,pos,gap,fun m _ => cone_endpoint up rate m⟩

/-! ## E. The actual finite-width recurrence -/

theorem finite_width (w : V → V → Option ℕ) : ∃ d, 0 < d ∧ Width w d := by
  let Fits := fun (b a : V) (n : ℕ) => ∀ c, w b a = some c → c ≤ n
  have one (b a : V) : ∃ m, ∀ n, m ≤ n → Fits b a n := by
    refine ⟨(w b a).getD 0,?_⟩
    intro n hn c hc
    simpa [hc] using hn
  have rows (b : V) : ∃ m, ∀ n, m ≤ n → ∀ a, Fits b a n :=
    uniform (P := Fits b) (one b)
  obtain ⟨d,h⟩ := uniform (P := fun b n => ∀ a, Fits b a n) rows
  exact ⟨d+1,Nat.succ_pos _,h _ (Nat.le_succ d)⟩

theorem translation (up : Ranked w rank) (hp : 0 < p) (hq : 0 < q)
    (cop : Nat.Coprime p q) (cmp : Comparison w p q) (hit : ∃ z, Attains w p q z) :
    Translation (fastSet w p q) p q (Ba w) := by
  obtain ⟨d,pos,width⟩ := finite_width w
  obtain ⟨N,K,bd⟩ := bounded up cmp
  exact actual up width pos (inhabited hit) hp hq cop bd (slow_rates up hp cmp)

end P2A.EndpointRates
