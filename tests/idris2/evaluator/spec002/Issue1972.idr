COUNT : Nat

%spec count
test : (count : Nat) -> IO ()
test Z = putStrLn "Done"
test (S k) = putStrLn "\{show $ S k} to go" >> test k

main : IO ()
main = test COUNT
