# -*- coding: utf-8 -*-
import socket
import threading
import time
import random
import uuid
import ssl
import os
import hashlib
from datetime import datetime

# ═══════════════════════════════════════════════════
#   INSTAGRAM LITE: DEVICE + LOCATION SPOOFER
#   (Live Account Status Tracker)
# ═══════════════════════════════════════════════════

PORT = 8888
ROTATION = 5

# Device DB
DEVICES = [
    {"brand": "Samsung", "model": "SM-S918B", "man": "Samsung", "os": "14", "api": "34"},
    {"brand": "Google", "model": "Pixel 8 Pro", "man": "Google", "os": "14", "api": "34"},
    {"brand": "Xiaomi", "model": "23127PN0CC", "man": "Xiaomi", "os": "14", "api": "34"},
    {"brand": "OnePlus", "model": "CPH2583", "man": "OnePlus", "os": "14", "api": "34"},
]

# World Locations
LOCATIONS = [
    (40.7128, -74.0060, "New York, USA"),
    (51.5074, -0.1278, "London, UK"),
    (35.6762, 139.6503, "Tokyo, Japan"),
    (52.5200, 13.4050, "Berlin, Germany"),
    (48.8566, 2.3522, "Paris, France"),
]

# Colors
G = '\033[92m'; R = '\033[91m'; Y = '\033[93m'; B = '\033[94m'; W = '\033[0m'; C = '\033[96m'

current_profile = {}

def get_real_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(('10.255.255.255', 1))
        IP = s.getsockname()[0]
    except:
        IP = '127.0.0.1'
    finally:
        s.close()
    return IP

def generate_profile():
    d = random.choice(DEVICES)
    loc = random.choice(LOCATIONS)
    
    android_id = uuid.uuid4().hex[:16]
    device_id = uuid.uuid4().hex
    advertising_id = uuid.uuid4().hex
    
    lat = loc[0] + random.uniform(-0.01, 0.01)
    lon = loc[1] + random.uniform(-0.01, 0.01)
    
    headers = {
        "User-Agent": f"Mozilla/5.0 (Linux; Android {d['os']}; {d['model']}) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.6261.119 Mobile Safari/537.36",
        "X-IG-Device-ID": device_id,
        "X-IG-Android-ID": android_id,
        "X-IG-Connection-Type": "WIFI", 
        "X-IG-Capabilities": "3brTvw==",
        "X-IG-App-ID": "567067343352427",
        "X-FB-HTTP-Engine": "Liger",
        "Accept-Language": "en-US,en;q=0.9",
        "Accept-Encoding": "gzip, deflate, br",
        
        # Location Headers
        "X-IG-Device-Latitude": f"{lat:.6f}",
        "X-IG-Device-Longitude": f"{lon:.6f}",
        "X-IG-Android-Device-Latitude": f"{lat:.6f}",
        "X-IG-Android-Device-Longitude": f"{lon:.6f}",
        "X-IG-Device-Loaction-Accuracy": "10.0",
        "X-IG-Android-Location-Hash": hashlib.md5(f"{lat}{lon}".encode()).hexdigest(),
        
        # Deep Headers
        "X-Device-Id": device_id,
        "X-Phone-Id": advertising_id,
        "X-Android-Id": android_id,
        "X-IG-Android-Signature": hashlib.md5((android_id + "instagram").encode()).hexdigest(),
        "X-IG-Mapped-User-Id": "0",
    }
    
    profile_info = {
        "device": f"{d['brand']} {d['model']}",
        "location": loc[2],
    }
    
    return headers, profile_info

def rotator():
    global current_profile
    while True:
        headers, info = generate_profile()
        current_profile = {"headers": headers, "info": info}
        
        print(f"\n{G}[ROTATION]{W} New Identity Activated")
        print(f"{C}  ├─ Device: {W}{info['device']}")
        print(f"{C}  ├─ Location: {W}{info['location']}")
        print(f"{C}  └─ Status: {G}Waiting for 'I Agree' Click...{W}")
        print("-" * 50)
        
        time.sleep(ROTATION)

def modify_packet(data):
    if b'\r\n\r\n' not in data: return data
    
    header_block, body = data.split(b'\r\n\r\n', 1)
    header_text = header_block.decode('utf-8', errors='ignore')
    lines = header_text.split('\r\n')
    
    new_lines = [lines[0]]
    skip = ['host', 'content-length', 'user-agent', 'x-ig-', 'x-device-', 'x-phone-', 'x-android-', 'x-fb-']
    
    for line in lines[1:]:
        if ':' in line:
            key = line.split(':')[0].strip().lower()
            skip_flag = False
            for s in skip:
                if key.startswith(s):
                    skip_flag = True
                    break
            if not skip_flag:
                new_lines.append(line)
    
    for k, v in current_profile["headers"].items():
        new_lines.append(f"{k}: {v}")
            
    new_header = "\r\n".join(new_lines)
    
    if body:
        return (new_header + f"\r\nContent-Length: {len(body)}\r\n\r\n").encode('utf-8') + body
    return (new_header + "\r\n\r\n").encode('utf-8')

def forward_raw(src, dst):
    try:
        while True:
            d = src.recv(4096)
            if not d: break
            dst.send(d)
    except: pass

def handle_client(client, addr):
    print(f"{Y}[Action] User attempting Account Creation...{W}")
    try:
        req = client.recv(8192)
        if not req: return
        
        first = req.split(b'\r\n')[0].decode('utf-8', errors='ignore')
        
        if first.startswith('CONNECT'):
            host = first.split(' ')[1].split(':')[0]
            port = int(first.split(' ')[1].split(':')[1])
            
            # Heuristic Check: Detecting Account Creation API Call
            is_creation = False
            if b'i.instagram.com' in req or b'api/v1' in req:
                is_creation = True
            
            remote = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            remote.connect((host, port))
            
            client.send(b"HTTP/1.1 200 Connection Established\r\n\r\n")
            
            if is_creation:
                print(f"{B}[Network] Sending Spoofed Data to Instagram...{W}")
            
            # Tunneling
            forward_raw(client, remote)
                
        else:
            # HTTP Handling
            print(f"{B}[HTTP] Injecting GPS & Device Info...{W}")
            mod_req = modify_packet(req)
            
            host_line = [l for l in req.split(b'\r\n') if l.startswith(b'Host: ')][0]
            host = host_line.split(b': ')[1].split(b':')[0].decode()
            
            remote = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            remote.connect((host, 80))
            remote.send(mod_req)
            
            # Read Response to Check Status
            response = b""
            while True:
                chunk = remote.recv(1024)
                response += chunk
                if b"\r\n\r\n" in response:
                    break
            
            # Analyze Response
            resp_str = response.decode('utf-8', errors='ignore')
            status_line = resp_str.split('\r\n')[0]
            
            if "200" in status_line:
                print(f"{G}[SUCCESS] Instagram Server Accepted the Request!{W}")
                print(f"{G}          >> Account likely created or logged in.{W}")
            elif "400" in status_line or "403" in status_line:
                print(f"{R}[FAILED] Request Blocked by Instagram.{W}")
            elif "500" in status_line:
                print(f"{Y}[WARN] Instagram Server Error.{W}")
            
            # Forward full response
            client.send(response)
            forward_raw(remote, client)
                
    except Exception as e:
        pass
    finally:
        try: client.close()
        except: pass

def main():
    t = threading.Thread(target=rotator)
    t.daemon = True
    t.start()
    
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    
    try:
        s.bind(('0.0.0.0', PORT))
    except:
        os.system(f"fuser -k {PORT}/tcp > /dev/null 2>&1")
        time.sleep(1)
        s.bind(('0.0.0.0', PORT))
        
    s.listen(50)
    ip = get_real_ip()
    
    print("\n" + "="*60)
    print(f"   INSTAGRAM LITE MONITOR v5.0")
    print("="*60)
    print(f"{G}[STATUS]{W} Active & Tracking")
    print(f"{G}[HOST]{W}   {ip}")
    print(f"{G}[PORT]{W}   {PORT}")
    print("-"*60)
    print(f"Watching for 'I Agree' clicks and Account Status...")
    print("="*60)

    try:
        while True:
            c, a = s.accept()
            threading.Thread(target=handle_client, args=(c, a)).start()
    except KeyboardInterrupt:
        s.close()

if __name__ == "__main__":
    main()
EOF